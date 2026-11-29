import Theorems.RamseyTheorem.A

/-!
# Ramsey's theorem (multicolour): proof of `A.Statement`

Classical neighbourhood induction on `∑ n i`. If some `n i = 0` the empty set works. Otherwise take
`R = 1 + ∑ i, R(n - e_i)`. Pick a vertex `v`; the other vertices split by the colour of the edge
to `v`; some class `i` has at least `R(n - e_i)` vertices; inside it either colour `i` has a
clique of order `n i - 1` (add `v`) or some other colour `j` has a clique of order `n j`.
-/

namespace TuriMath.RamseyTheorem

open A

theorem ramsey_aux (c : ℕ) : ∀ N : ℕ, ∀ n : Fin c → ℕ, ∑ i, n i = N →
    ∃ R : ℕ, ∀ (V : Type) [DecidableEq V] (χ : V → V → Fin c), (∀ x y, χ x y = χ y x) →
      ∀ T : Finset V, R ≤ T.card →
        ∃ i : Fin c, ∃ S ⊆ T, S.card = n i ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ x y = i := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n hN
  by_cases h0 : ∃ i, n i = 0
  · obtain ⟨i, hi⟩ := h0
    exact ⟨0, fun V _ χ _ T _ => ⟨i, ∅, Finset.empty_subset _, by simp [hi], by simp⟩⟩
  push Not at h0
  have hlt : ∀ i, ∑ j, Function.update n i (n i - 1) j < N := by
    intro i
    rw [← hN]
    apply Finset.sum_lt_sum
    · intro j _
      by_cases h : j = i
      · subst h; simp
      · simp [Function.update_of_ne h]
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      have := h0 i
      simp; omega
  choose R hR using fun i => ih _ (hlt i) (Function.update n i (n i - 1)) rfl
  refine ⟨∑ i, R i + 1, ?_⟩
  intro V _ χ hsymm T hT
  have hne : T.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨v, hv⟩ := hne
  set T' := T.erase v with hT'
  have hcard' : ∑ i, R i ≤ T'.card := by
    rw [hT', Finset.card_erase_of_mem hv]; omega
  let C : Fin c → Finset V := fun i => T'.filter (fun w => χ v w = i)
  have hsum : ∑ i, (C i).card = T'.card :=
    (Finset.card_eq_sum_card_fiberwise (f := fun w => χ v w) (s := T') (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hex : ∃ i, R i ≤ (C i).card := by
    by_contra hcon
    push Not at hcon
    have : ∑ i, (C i).card < ∑ i, R i :=
      Finset.sum_lt_sum_of_nonempty ⟨χ v v, Finset.mem_univ _⟩ (fun i _ => hcon i)
    omega
  obtain ⟨i, hi⟩ := hex
  have hCT : C i ⊆ T' := Finset.filter_subset _ _
  have hCv : ∀ w ∈ C i, χ v w = i := fun w hw => (Finset.mem_filter.mp hw).2
  have hvC : ∀ w ∈ C i, w ≠ v := fun w hw =>
    Finset.ne_of_mem_erase (hCT hw)
  obtain ⟨j, S, hS, hScard, hSmono⟩ :=
    hR i V χ hsymm (C i) hi
  have hST : S ⊆ T := fun x hx => Finset.mem_of_mem_erase (hCT (hS hx))
  by_cases hji : j = i
  · subst hji
    have hvS : v ∉ S := fun h => hvC v (hS h) rfl
    refine ⟨j, insert v S, ?_, ?_, ?_⟩
    · exact Finset.insert_subset hv hST
    · rw [Finset.card_insert_of_notMem hvS, hScard]
      simp
      have := h0 j; omega
    · intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact hCv y (hS hy)
      · rw [hsymm]; exact hCv x (hS hx)
      · exact hSmono x hx y hy hxy
  · refine ⟨j, S, hST, ?_, hSmono⟩
    · rw [hScard, Function.update_of_ne hji]

theorem main : A.Statement := by
  intro c n
  by_cases hc : c = 0
  · subst hc
    exact ⟨2, fun f => (f ⟨s(0, 1), by simp⟩).elim0⟩
  · obtain ⟨R, hR⟩ := ramsey_aux c _ n rfl
    refine ⟨R, fun f => ?_⟩
    classical
    let χ : Fin R → Fin R → Fin c := fun x y =>
      if h : x ≠ y then f ⟨s(x, y), by simpa using h⟩ else ⟨0, Nat.pos_of_ne_zero hc⟩
    have hsymm : ∀ x y, χ x y = χ y x := by
      intro x y
      by_cases h : x = y
      · subst h; rfl
      · simp [χ, h, Ne.symm h, Sym2.eq_swap]
    obtain ⟨i, S, -, hcard, hmono⟩ :=
      hR (Fin R) χ hsymm Finset.univ (by simp)
    refine ⟨i, S, ⟨fun x hx y hy hxy => ?_, hcard⟩⟩
    rw [colourClass_adj]
    refine ⟨hxy, ?_⟩
    have := hmono x hx y hy hxy
    simpa [χ, hxy] using this

end TuriMath.RamseyTheorem
