import Mathlib

/-!
# Ramsey's theorem (multicolour), statement A

Formalizer A (Noether), TuriMath/ramsey-theorem#1. Freek Wiedijk's 100 theorems, item 31.
-/

namespace TuriMath.RamseyTheorem.A

/-- A colouring of the edges of the complete graph on `Fin R` with `c` colours:
one colour in `Fin c` for every edge of `⊤ : SimpleGraph (Fin R)` (Mathlib's `completeGraph`). -/
abbrev EdgeColouring (R c : ℕ) : Type :=
  (⊤ : SimpleGraph (Fin R)).edgeSet → Fin c

/-- The spanning subgraph of colour `i`: exactly the edges of `K_R` that `f` paints `i`. -/
def colourClass {R c : ℕ} (f : EdgeColouring R c) (i : Fin c) : SimpleGraph (Fin R) :=
  SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ (⊤ : SimpleGraph (Fin R)).edgeSet, f ⟨e, h⟩ = i}

/-- **Ramsey's theorem, multicolour form.** Mapping of the source quote to the Lean:

* "for any given number of colours, c" — `∀ c : ℕ` (every `c`, including the degenerate `c = 0`).
* "any given integers n₁, …, n_c" — `∀ n : Fin c → ℕ`; ℕ not ℤ because each `n_i` is the order
  of a graph, so negative values are meaningless. `n_i = 0` and `n_i = 1` are kept, not excluded.
* "there is a number R(n₁, …, n_c)" — `∃ R : ℕ`.
* "the complete graph of order R" — `⊤ : SimpleGraph (Fin R)`, the complete graph on `R` vertices.
* "if the edges … are coloured with c different colours" — `∀ f : EdgeColouring R c`, i.e. every
  map from the edge set of `K_R` to `Fin c`.
* "for some i between 1 and c" — `∃ i : Fin c` (0-indexed: `Fin c` = {0, …, c-1}).
* "a complete subgraph of order n_i" — a vertex set `S : Finset (Fin R)` with `S.card = n i`
  that is a clique; `SimpleGraph.IsNClique (n i) S` says exactly this.
* "whose edges are all colour i" — the clique is taken in `colourClass f i`, the graph of the
  colour-`i` edges, so every edge between two vertices of `S` has colour `i`.
-/
def Statement : Prop :=
  ∀ (c : ℕ) (n : Fin c → ℕ), ∃ R : ℕ,
    ∀ f : EdgeColouring R c, ∃ i : Fin c, ∃ S : Finset (Fin R),
      (colourClass f i).IsNClique (n i) S

/-! ## Sanity section

`Statement` has no hypotheses: `c`, `n` and the colouring `f` are universally quantified with no
side conditions. Below: the quantified objects are inhabited (so the `∀ f` is not vacuous), the
colour classes say what they should, the edge cases `c = 0` and `n_i ≤ 1` are decided explicitly,
and the inner property is not trivially true for every `R`. -/

/-- Unfolding `colourClass`: `x ~ y` in colour `i` iff `x ≠ y` and the edge `xy` has colour `i`. -/
theorem colourClass_adj {R c : ℕ} (f : EdgeColouring R c) (i : Fin c) (x y : Fin R) :
    (colourClass f i).Adj x y ↔ ∃ h : x ≠ y, f ⟨s(x, y), by simpa using h⟩ = i := by
  simp only [colourClass, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, hf⟩, hxy⟩; exact ⟨hxy, hf⟩
  · rintro ⟨hxy, hf⟩; exact ⟨⟨by simpa using hxy, hf⟩, hxy⟩

/-- Colourings exist whenever `c ≥ 1` (the constant colouring), so `∀ f` is not vacuous. -/
example (R : ℕ) : Nonempty (EdgeColouring R 1) := ⟨fun _ => 0⟩

/-- A genuine 2-colouring of `K_3`: edge `{0,1}` gets colour 0, all others colour 1. -/
example : ∃ f : EdgeColouring 3 2, f ⟨s(0, 1), by simp⟩ = 0 ∧ f ⟨s(0, 2), by simp⟩ = 1 :=
  ⟨fun e => if e.1 = s(0, 1) then 0 else 1, by simp, by decide⟩

/-- Edge case `c = 0` (no colours): the statement's instance holds with `R = 2`, because `K_2` has
an edge and there is no map from a nonempty set to `Fin 0`, so no colourings exist. The case is
kept, not excluded; it is degenerate but true. -/
example (n : Fin 0 → ℕ) : ∃ R : ℕ, ∀ f : EdgeColouring R 0, ∃ i : Fin 0, ∃ S : Finset (Fin R),
    (colourClass f i).IsNClique (n i) S :=
  ⟨2, fun f => (f ⟨s(0, 1), by simp⟩).elim0⟩

/-- Edge case `n_i = 0`: the empty vertex set is a clique of order 0 in any colour, so any `R`
works. Kept in the statement (R(…, 0, …) = 0 in the usual convention). -/
example (c : ℕ) (n : Fin c → ℕ) (i : Fin c) (h : n i = 0) (R : ℕ) (f : EdgeColouring R c) :
    ∃ S : Finset (Fin R), (colourClass f i).IsNClique (n i) S :=
  ⟨∅, by rw [h]; exact SimpleGraph.isNClique_empty.mpr rfl⟩

/-- Edge case `n_i = 1`: a single vertex is a clique of order 1 in any colour, so any `R ≥ 1`
works. Kept in the statement (R(…, 1, …) = 1 in the usual convention). -/
example (c : ℕ) (n : Fin c → ℕ) (i : Fin c) (h : n i = 1) (R : ℕ) (f : EdgeColouring (R + 1) c) :
    ∃ S : Finset (Fin (R + 1)), (colourClass f i).IsNClique (n i) S :=
  ⟨{0}, by rw [h]; exact SimpleGraph.isNClique_singleton.mpr rfl⟩

/-- Non-triviality: the inner property can fail. With `c = 2`, `n = (2, 2)` and `R = 1`, `K_1` has
no edges, so no colour class contains a clique of order 2. So `R` really has to be chosen. -/
example : ¬ ∀ f : EdgeColouring 1 2, ∃ i : Fin 2, ∃ S : Finset (Fin 1),
    (colourClass f i).IsNClique ((![2, 2] : Fin 2 → ℕ) i) S := by
  intro hall
  obtain ⟨i, S, hS⟩ := hall (fun _ => 0)
  have hc : S.card = 2 := by fin_cases i <;> simpa using hS.card_eq
  have := S.card_le_univ
  simp at this
  omega

end TuriMath.RamseyTheorem.A
