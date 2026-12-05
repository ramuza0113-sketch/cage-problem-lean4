module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card

/-!
# Basic Definitions for the Cage Problem and Bilateral Bipartite Excision

We use the exact `IsRegularOfGirth`, `CageLowerBound`, and `CageUpperBound` predicates matching
`LeapsInBounds.Cage` (`Mathlib.Combinatorics.SimpleGraph.Girth`), together with finite
bipartite incidence structures for $(s, 0)$-, $(0, s)$-, and $s$-good substructures.
-/

@[expose] public section

namespace CageProblem

open SimpleGraph

/-- `G` is `k`-regular with exact extended girth `g` (`G.egirth = g`). -/
def IsRegularOfGirth {V : Type*} (G : SimpleGraph V) (k g : ℕ) : Prop :=
  (∀ v, (G.neighborSet v).ncard = k) ∧ G.egirth = g

/-- `n(k, g) ≥ n`: no graph on fewer than `n` vertices is `k`-regular of girth `g`. -/
def CageLowerBound (k g n : ℕ) : Prop :=
  ∀ m < n, ∀ G : SimpleGraph (Fin m), ¬ IsRegularOfGirth G k g

/-- `n(k, g) ≤ n`: there exists a graph on `n` vertices that is `k`-regular of girth `g`. -/
def CageUpperBound (k g n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), IsRegularOfGirth G k g

/-- Sanity check: any valid lower bound is at most any valid upper bound. -/
theorem cageLowerBound_le_of_upperBound {k g m n : ℕ}
    (hl : CageLowerBound k g m) (hu : CageUpperBound k g n) : m ≤ n := by
  by_contra h
  obtain ⟨G, hG⟩ := hu
  exact hl n (by omega) G hG

/-- Equivalent characterization of `(G.neighborSet v).ncard` via `G.degree v` on finite types. -/
lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

/-- A finite $r$-regular bipartite incidence structure on $(\mathcal{P}, \mathcal{L})$. -/
structure RegularBipartiteIncidence (P L : Type*) [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] (r : ℕ) where
  inc : P → L → Prop
  [decInc : DecidableRel inc]
  point_deg : ∀ x : P, (Finset.univ.filter (fun l => inc x l)).card = r
  line_deg : ∀ l : L, (Finset.univ.filter (fun x => inc x l)).card = r

attribute [instance] RegularBipartiteIncidence.decInc

namespace RegularBipartiteIncidence

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L] {r : ℕ}

/-- Lines incident with a point `x`. -/
def pointPencil (B : RegularBipartiteIncidence P L r) (x : P) : Finset L :=
  Finset.univ.filter (fun l => B.inc x l)

/-- Points incident with a line `l`. -/
def lineShadow (B : RegularBipartiteIncidence P L r) (l : L) : Finset P :=
  Finset.univ.filter (fun x => B.inc x l)

@[simp]
lemma mem_pointPencil (B : RegularBipartiteIncidence P L r) (x : P) (l : L) :
    l ∈ B.pointPencil x ↔ B.inc x l := by
  simp [pointPencil]

@[simp]
lemma mem_lineShadow (B : RegularBipartiteIncidence P L r) (l : L) (x : P) :
    x ∈ B.lineShadow l ↔ B.inc x l := by
  simp [lineShadow]

@[simp]
lemma card_pointPencil (B : RegularBipartiteIncidence P L r) (x : P) :
    (B.pointPencil x).card = r := B.point_deg x

@[simp]
lemma card_lineShadow (B : RegularBipartiteIncidence P L r) (l : L) :
    (B.lineShadow l).card = r := B.line_deg l

/-- Double-counting equality: in an $r$-regular bipartite incidence structure with $r > 0$,
$|\mathcal{P}| = |\mathcal{L}|$. -/
theorem card_points_eq_card_lines (B : RegularBipartiteIncidence P L r) (hr : 0 < r) :
    Fintype.card P = Fintype.card L := by
  have hsum :
      ∑ x : P, (B.pointPencil x).card = ∑ l : L, (B.lineShadow l).card := by
    simp only [pointPencil, lineShadow, Finset.card_filter]
    exact Finset.sum_comm
  simp only [card_pointPencil, card_lineShadow, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    at hsum
  exact Nat.eq_of_mul_eq_mul_right hr hsum

end RegularBipartiteIncidence

end CageProblem
