import Theorems.RamseyTheorem.A
import Theorems.RamseyTheorem.B

/-!
# Ramsey's theorem: statements A and B are equivalent

Matching proof: a colouring in one formulation is translated to the other (unordered edge
`s(x,y)` ↔ ordered pair `x < y`), and monochromatic cliques are translated back.
-/

namespace TuriMath.RamseyTheorem

open A B

/-- From a B-colouring (ordered pairs) to an A-colouring (unordered edges). -/
def toA {R c : ℕ} (col : B.Edge R → Fin c) : A.EdgeColouring R c := fun e =>
  col ⟨((Sym2.sortEquiv e.1).1.1, (Sym2.sortEquiv e.1).1.2), by
    have h1 := (Sym2.sortEquiv e.1).2
    refine lt_of_le_of_ne h1 ?_
    intro h
    have he := e.2
    have : e.1 = Sym2.sortEquiv.symm (Sym2.sortEquiv e.1) := by simp
    rw [this] at he
    revert he h
    generalize Sym2.sortEquiv e.1 = p
    obtain ⟨⟨a, b⟩, hp⟩ := p
    intro h he
    simp only at h
    subst h
    simp [Sym2.sortEquiv] at he⟩

/-- From an A-colouring to a B-colouring. -/
def toB {R c : ℕ} (f : A.EdgeColouring R c) : B.Edge R → Fin c := fun p =>
  f ⟨s(p.1.1, p.1.2), by simpa using ne_of_lt p.2⟩

theorem toB_apply {R c : ℕ} (f : A.EdgeColouring R c) (x y : Fin R) (h : x < y) :
    toB f ⟨(x, y), h⟩ = f ⟨s(x, y), by simpa using ne_of_lt h⟩ := rfl

theorem toA_apply {R c : ℕ} (col : B.Edge R → Fin c) (x y : Fin R) (h : x < y) :
    toA col ⟨s(x, y), by simpa using ne_of_lt h⟩ = col ⟨(x, y), h⟩ := by
  unfold toA
  have : Sym2.sortEquiv s(x, y) = ⟨(x, y), h.le⟩ := by
    simp [Sym2.sortEquiv, h.le]
  simp only [this]

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA c n
    obtain ⟨R, hR⟩ := hA c n
    refine ⟨R, fun col => ?_⟩
    obtain ⟨i, S, hS⟩ := hR (toA col)
    refine ⟨i, S, hS.card_eq, fun x hx y hy h => ?_⟩
    have hadj := hS.isClique hx hy (ne_of_lt h)
    rw [A.colourClass_adj] at hadj
    obtain ⟨hne, hf⟩ := hadj
    rw [toA_apply] at hf
    exact hf
  · intro hB c n
    obtain ⟨R, hR⟩ := hB c n
    refine ⟨R, fun f => ?_⟩
    obtain ⟨i, S, hcard, hS⟩ := hR (toB f)
    refine ⟨i, S, ?_, hcard⟩
    intro x hx y hy hxy
    rw [A.colourClass_adj]
    refine ⟨hxy, ?_⟩
    rcases lt_or_gt_of_ne hxy with h | h
    · exact hS x hx y hy h
    · have := hS y hy x hx h
      rw [toB_apply] at this
      exact (congrArg f (Subtype.ext Sym2.eq_swap)).trans this

end TuriMath.RamseyTheorem
