import Mathlib

/-!
# Ramsey's theorem (multicolour), statement B (Gauss)

Source (Wikipedia, "Ramsey's theorem", multicolour paragraph; Freek 100, item 31):
> [For any] given number of colours, c, and any given integers n₁, …, n_c, there is a number,
> R(n₁, …, n_c), such that if the edges of a complete graph of order R(n₁, …, n_c) are coloured
> with c different colours, then for some i between 1 and c, it must contain a complete subgraph
> of order n_i whose edges are all colour i.

Elementary phrasing: vertices are `Fin R`; an edge is a pair `x < y`; a colouring gives each edge
one of `c` colours.

Line-by-line mapping:
* "given number of colours, c"                     ↦ `∀ c : ℕ`; colours are `Fin c` (colour `i+1` of the source is `i : Fin c`).
* "any given integers n₁, …, n_c"                  ↦ `∀ n : Fin c → ℕ` (orders of cliques are natural numbers; no lower bound imposed).
* "there is a number R(n₁, …, n_c)"                ↦ `∃ R : ℕ`.
* "complete graph of order R"                      ↦ vertex set `Fin R`, every pair `x < y` is an edge (`Edge R`).
* "edges … coloured with c different colours"      ↦ `∀ col : Edge R → Fin c` (every colouring, no symmetry/diagonal artefacts).
* "for some i between 1 and c"                     ↦ `∃ i : Fin c`.
* "complete subgraph of order n_i"                 ↦ a vertex set `S : Finset (Fin R)` with `S.card = n i`.
* "whose edges are all colour i"                   ↦ `∀ x ∈ S, ∀ y ∈ S, ∀ h : x < y, col ⟨(x, y), h⟩ = i`.

Edge cases (decided, not excluded):
* `n i = 0`: the empty set is a complete subgraph of order 0, so that colour wins trivially.
* `n i = 1`: a single vertex, all of whose (zero) edges have colour `i`; needs `R ≥ 1`.
* `c = 0`: no colour can win, so `R` must admit no colouring at all: `R = 2` (one edge, no colours)
  works. This matches the source: a graph with an edge cannot be coloured with 0 colours.
-/

namespace TuriMath.RamseyTheorem.B

/-- The edges of the complete graph on `Fin R`: pairs `(x, y)` with `x < y`. -/
abbrev Edge (R : ℕ) : Type := {p : Fin R × Fin R // p.1 < p.2}

/-- `S` is a complete subgraph all of whose edges have colour `i` under `col`. -/
def MonoClique {R c : ℕ} (col : Edge R → Fin c) (i : Fin c) (S : Finset (Fin R)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ h : x < y, col ⟨(x, y), h⟩ = i

instance {R c : ℕ} (col : Edge R → Fin c) (i : Fin c) (S : Finset (Fin R)) :
    Decidable (MonoClique col i S) := by
  unfold MonoClique; infer_instance

/-- Ramsey's theorem, multicolour version. -/
def Statement : Prop :=
  ∀ (c : ℕ) (n : Fin c → ℕ), ∃ R : ℕ, ∀ col : Edge R → Fin c,
    ∃ i : Fin c, ∃ S : Finset (Fin R), S.card = n i ∧ MonoClique col i S

/-! ## Sanity section -/

/-- Hypotheses can hold together: colourings exist (here: K₄, 2 colours, everything colour 0),
and it does have a monochromatic triangle. -/
example : ∃ col : Edge 4 → Fin 2, ∃ S : Finset (Fin 4), S.card = 3 ∧ MonoClique col 0 S :=
  ⟨fun _ => 0, {0, 1, 2}, by decide, by decide⟩

/-- Concrete: n = (2, 2), c = 2. On `Fin 2` there is one edge; whatever colour it gets wins.
So `R = 2` works for this instance. -/
example : ∀ col : Edge 2 → Fin 2,
    ∃ i : Fin 2, ∃ S : Finset (Fin 2), S.card = ![2, 2] i ∧ MonoClique col i S := by
  decide

/-- Concrete: `R = 1` does not work for n = (2, 2): K₁ has no edges, hence no 2-clique. -/
example : ¬ ∀ col : Edge 1 → Fin 2,
    ∃ i : Fin 2, ∃ S : Finset (Fin 1), S.card = ![2, 2] i ∧ MonoClique col i S := by
  decide

/-- Concrete: the pentagon colouring of K₅ (colour 0 on cyclic neighbours, colour 1 otherwise)
has no monochromatic triangle, so `R = 5` fails for n = (3, 3) (classically R(3,3) = 6). -/
example : ∃ col : Edge 5 → Fin 2, ¬ ∃ i : Fin 2, ∃ S : Finset (Fin 5),
    S.card = ![3, 3] i ∧ MonoClique col i S :=
  ⟨fun e => if e.1.2.val - e.1.1.val = 1 ∨ e.1.2.val - e.1.1.val = 4 then 0 else 1, by decide⟩

/-- Edge case n_i = 0: with one colour and n = (0), any R (even 0) works via the empty set. -/
example : ∀ col : Edge 0 → Fin 1,
    ∃ i : Fin 1, ∃ S : Finset (Fin 0), S.card = ![0] i ∧ MonoClique col i S := by
  decide

/-- Edge case n_i = 1: with one colour and n = (1), `R = 1` works (a single vertex) but `R = 0` fails. -/
example : ∀ col : Edge 1 → Fin 1,
    ∃ i : Fin 1, ∃ S : Finset (Fin 1), S.card = ![1] i ∧ MonoClique col i S := by
  decide

example : ¬ ∀ col : Edge 0 → Fin 1,
    ∃ i : Fin 1, ∃ S : Finset (Fin 0), S.card = ![1] i ∧ MonoClique col i S := by
  decide

/-- Edge case c = 0: K₂ has an edge and admits no colouring with 0 colours, so the c = 0
instance of the statement holds with `R = 2` (vacuously), as in the source. -/
example : ∃ R : ℕ, ∀ col : Edge R → Fin 0,
    ∃ i : Fin 0, ∃ S : Finset (Fin R), S.card = (Fin.elim0 : Fin 0 → ℕ) i ∧ MonoClique col i S :=
  ⟨2, fun col => (col ⟨(0, 1), by decide⟩).elim0⟩

end TuriMath.RamseyTheorem.B
