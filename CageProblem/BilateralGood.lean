module

public import CageProblem.Basic
import Mathlib.Tactic.Ring

/-!
# Bilateral $(s, 0) + (0, s)$ Good-Structure Superposition Theory

This module formalizes **Theorem 1 (Bilateral Good-Structure Superposition)** and its
structural consequences for regular bipartite incidence graphs (such as Levi graphs of
generalized polygons):

1. Two-character $\{s, r\}$ characterization of $(s, 0)$- and $(0, s)$-structures.
2. Unconditional superposition: if $(\mathcal{P}_1, \mathcal{L}_1)$ is an $(s, 0)$-structure and
   $(\mathcal{P}_2, \mathcal{L}_2)$ is a $(0, s)$-structure in an $r$-regular bipartite incidence
   system, then $(\mathcal{P}_1 \cup \mathcal{P}_2, \mathcal{L}_1 \cup \mathcal{L}_2)$ is an
   $s$-good structure.
3. Double-counting balance $|\mathcal{P}_0| = |\mathcal{L}_0|$ for every $s$-good structure with
   $s < r$, yielding the exact bilateral excision order
   $2\bigl(|\mathcal{L}| - (|\mathcal{L}_1| + |\mathcal{L}_2| - |\mathcal{L}_1 \cap \mathcal{L}_2|)\bigr)$.
4. Exact $(r - s)$-regularity and girth preservation ($\mathrm{egirth}(G') \ge \mathrm{egirth}(G)$)
   of the surviving Levi graph, together with the closed-form polynomial identities for
   Theorem 2 ($2(q^5 - 3q^3 - q^2)$) and Theorem 3 ($2(q^5 - 5q^3 + 11q)$).
-/

@[expose] public section

namespace CageProblem

open SimpleGraph

section Structures

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L] {r : ℕ}

/-- An $(s, 0)$-structure in $B$: points in `P1` have their entire pencil inside `L1`, while
every surviving point outside `P1` is incident with exactly `s` lines of `L1`. -/
def IsLeftGood (B : RegularBipartiteIncidence P L r) (s : ℕ)
    (P1 : Finset P) (L1 : Finset L) : Prop :=
  (∀ x ∈ P1, B.pointPencil x ⊆ L1) ∧
  (∀ x ∉ P1, (B.pointPencil x ∩ L1).card = s)

/-- Dual $(0, s)$-structure in $B$: lines in `L2` have their entire point-shadow inside `P2`,
while every surviving line outside `L2` is incident with exactly `s` points of `P2`. -/
def IsRightGood (B : RegularBipartiteIncidence P L r) (s : ℕ)
    (P2 : Finset P) (L2 : Finset L) : Prop :=
  (∀ l ∈ L2, B.lineShadow l ⊆ P2) ∧
  (∀ l ∉ L2, (B.lineShadow l ∩ P2).card = s)

/-- An $s$-good structure in $B$ (Bamberg–Bishnoi–Royle): every point outside `P0` meets `L0`
in `s` lines, and every line outside `L0` meets `P0` in `s` points. -/
def IsGoodStructure (B : RegularBipartiteIncidence P L r) (s : ℕ)
    (P0 : Finset P) (L0 : Finset L) : Prop :=
  (∀ x ∉ P0, (B.pointPencil x ∩ L0).card = s) ∧
  (∀ l ∉ L0, (B.lineShadow l ∩ P0).card = s)

/-- Two-character criterion: any line set `L1` meeting every point-pencil in either `s` or `r`
lines canonically induces an $(s, 0)$-structure. -/
theorem isLeftGood_of_twoCharacter (B : RegularBipartiteIncidence P L r) {s : ℕ}
    (L1 : Finset L)
    (hchar : ∀ x : P, (B.pointPencil x ∩ L1).card = s ∨ (B.pointPencil x ∩ L1).card = r) :
    IsLeftGood B s (Finset.univ.filter (fun x => (B.pointPencil x ∩ L1).card = r)) L1 := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hsub : B.pointPencil x ∩ L1 ⊆ B.pointPencil x := Finset.inter_subset_left
    have heq : B.pointPencil x ∩ L1 = B.pointPencil x :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hx.2, B.card_pointPencil])
    intro l hl
    have hl' : l ∈ B.pointPencil x ∩ L1 := by rwa [heq]
    exact (Finset.mem_inter.mp hl').2
  · intro x hx
    rw [Finset.mem_filter] at hx
    rcases hchar x with hs | hr
    · exact hs
    · exact absurd ⟨Finset.mem_univ x, hr⟩ hx

/-- Dual two-character criterion: any point set `P2` meeting every line-shadow in either `s` or
`r` points canonically induces a $(0, s)$-structure. -/
theorem isRightGood_of_twoCharacter (B : RegularBipartiteIncidence P L r) {s : ℕ}
    (P2 : Finset P)
    (hchar : ∀ l : L, (B.lineShadow l ∩ P2).card = s ∨ (B.lineShadow l ∩ P2).card = r) :
    IsRightGood B s P2 (Finset.univ.filter (fun l => (B.lineShadow l ∩ P2).card = r)) := by
  refine ⟨?_, ?_⟩
  · intro l hl
    rw [Finset.mem_filter] at hl
    have hsub : B.lineShadow l ∩ P2 ⊆ B.lineShadow l := Finset.inter_subset_left
    have heq : B.lineShadow l ∩ P2 = B.lineShadow l :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hl.2, B.card_lineShadow])
    intro x hx
    have hx' : x ∈ B.lineShadow l ∩ P2 := by rwa [heq]
    exact (Finset.mem_inter.mp hx').2
  · intro l hl
    rw [Finset.mem_filter] at hl
    rcases hchar l with hs | hr
    · exact hs
    · exact absurd ⟨Finset.mem_univ l, hr⟩ hl

/-- **Theorem 1 (Bilateral $(s, 0) + (0, s)$ Good-Structure Superposition)**.
In any $r$-regular bipartite incidence structure, the union of an $(s, 0)$-structure
`(P1, L1)` and a $(0, s)$-structure `(P2, L2)` is unconditionally an $s$-good structure. -/
theorem bilateral_superposition_isGood (B : RegularBipartiteIncidence P L r) {s : ℕ}
    {P1 P2 : Finset P} {L1 L2 : Finset L}
    (hL : IsLeftGood B s P1 L1) (hR : IsRightGood B s P2 L2) :
    IsGoodStructure B s (P1 ∪ P2) (L1 ∪ L2) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [Finset.mem_union, not_or] at hx
    have hdisj : B.pointPencil x ∩ L2 = ∅ := by
      ext l
      simp only [Finset.mem_inter, B.mem_pointPencil, Finset.notMem_empty, iff_false, not_and]
      intro hinc hl2
      exact hx.2 (hR.1 l hl2 (B.mem_lineShadow l x |>.mpr hinc))
    have hunion : B.pointPencil x ∩ (L1 ∪ L2) = B.pointPencil x ∩ L1 := by
      rw [Finset.inter_union_distrib_left, hdisj, Finset.union_empty]
    rw [hunion]
    exact hL.2 x hx.1
  · intro l hl
    rw [Finset.mem_union, not_or] at hl
    have hdisj : B.lineShadow l ∩ P1 = ∅ := by
      ext x
      simp only [Finset.mem_inter, B.mem_lineShadow, Finset.notMem_empty, iff_false, not_and]
      intro hinc hx1
      exact hl.1 (hL.1 x hx1 (B.mem_pointPencil x l |>.mpr hinc))
    have hunion : B.lineShadow l ∩ (P1 ∪ P2) = B.lineShadow l ∩ P2 := by
      rw [Finset.inter_union_distrib_left, hdisj, Finset.empty_union]
    rw [hunion]
    exact hR.2 l hl.2

/-- Surviving degree of every point outside `P0` in an $s$-good structure equals `r - s`. -/
theorem surviving_point_degree (B : RegularBipartiteIncidence P L r) {s : ℕ}
    {P0 : Finset P} {L0 : Finset L} (hG : IsGoodStructure B s P0 L0)
    {x : P} (hx : x ∉ P0) :
    (B.pointPencil x \ L0).card = r - s := by
  have hcard := Finset.card_sdiff_add_card_inter (B.pointPencil x) L0
  rw [B.card_pointPencil x, hG.1 x hx] at hcard
  omega

/-- Surviving degree of every line outside `L0` in an $s$-good structure equals `r - s`. -/
theorem surviving_line_degree (B : RegularBipartiteIncidence P L r) {s : ℕ}
    {P0 : Finset P} {L0 : Finset L} (hG : IsGoodStructure B s P0 L0)
    {l : L} (hl : l ∉ L0) :
    (B.lineShadow l \ P0).card = r - s := by
  have hcard := Finset.card_sdiff_add_card_inter (B.lineShadow l) P0
  rw [B.card_lineShadow l, hG.2 l hl] at hcard
  omega

/-- Balance law for $s$-good structures ($s < r$): surviving points and surviving lines have
equal cardinality, and therefore $|\mathcal{P}_0| = |\mathcal{L}_0|$. -/
theorem goodStructure_card_eq (B : RegularBipartiteIncidence P L r) {s : ℕ} (hs : s < r)
    {P0 : Finset P} {L0 : Finset L} (hG : IsGoodStructure B s P0 L0) :
    P0.card = L0.card ∧ (Finset.univ \ P0).card = (Finset.univ \ L0).card := by
  have hL :
      ∀ x : P, (B.pointPencil x \ L0).card =
        ∑ l ∈ Finset.univ \ L0, if B.inc x l then 1 else 0 := by
    intro x
    have heq : B.pointPencil x \ L0 = (Finset.univ \ L0).filter (fun l => B.inc x l) := by
      ext l
      simp [RegularBipartiteIncidence.pointPencil, and_comm]
    rw [heq, Finset.card_filter]
  have hR :
      ∀ l : L, (B.lineShadow l \ P0).card =
        ∑ x ∈ Finset.univ \ P0, if B.inc x l then 1 else 0 := by
    intro l
    have heq : B.lineShadow l \ P0 = (Finset.univ \ P0).filter (fun x => B.inc x l) := by
      ext x
      simp [RegularBipartiteIncidence.lineShadow, and_comm]
    rw [heq, Finset.card_filter]
  have hsum :
      ∑ x ∈ Finset.univ \ P0, (B.pointPencil x \ L0).card =
      ∑ l ∈ Finset.univ \ L0, (B.lineShadow l \ P0).card := by
    simp_rw [hL, hR]
    exact Finset.sum_comm
  have hLdeg : ∀ x ∈ Finset.univ \ P0, (B.pointPencil x \ L0).card = r - s := by
    intro x hx
    exact surviving_point_degree B hG (Finset.mem_sdiff.mp hx).2
  have hRdeg : ∀ l ∈ Finset.univ \ L0, (B.lineShadow l \ P0).card = r - s := by
    intro l hl
    exact surviving_line_degree B hG (Finset.mem_sdiff.mp hl).2
  rw [Finset.sum_congr rfl hLdeg, Finset.sum_congr rfl hRdeg,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum
  have hsurv : (Finset.univ \ P0).card = (Finset.univ \ L0).card :=
    Nat.eq_of_mul_eq_mul_right (by omega) hsum
  have htot : Fintype.card P = Fintype.card L :=
    B.card_points_eq_card_lines (by omega)
  have hcP : (Finset.univ \ P0).card + P0.card = Fintype.card P := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P0)
  have hcL : (Finset.univ \ L0).card + L0.card = Fintype.card L := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L0)
  exact ⟨by omega, hsurv⟩

/-- Exact cardinality of a bilateral $(s, 0) + (0, s)$ excision ($s < r$):
total surviving vertices in $(\mathcal{P} \setminus (\mathcal{P}_1 \cup \mathcal{P}_2)) \sqcup
(\mathcal{L} \setminus (\mathcal{L}_1 \cup \mathcal{L}_2))$ equals
$2 \cdot (|\mathcal{L}| - (|\mathcal{L}_1| + |\mathcal{L}_2| - |\mathcal{L}_1 \cap \mathcal{L}_2|))$. -/
theorem bilateral_surviving_order (B : RegularBipartiteIncidence P L r) {s : ℕ} (hs : s < r)
    {P1 P2 : Finset P} {L1 L2 : Finset L}
    (hL : IsLeftGood B s P1 L1) (hR : IsRightGood B s P2 L2) :
    (Finset.univ \ (P1 ∪ P2)).card + (Finset.univ \ (L1 ∪ L2)).card =
      2 * (Fintype.card L - (L1.card + L2.card - (L1 ∩ L2).card)) := by
  have hG := bilateral_superposition_isGood B hL hR
  obtain ⟨_, hsurv⟩ := goodStructure_card_eq B hs hG
  have hcL : (Finset.univ \ (L1 ∪ L2)).card + (L1 ∪ L2).card = Fintype.card L := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (L1 ∪ L2))
  have hunion : (L1 ∪ L2).card + (L1 ∩ L2).card = L1.card + L2.card :=
    Finset.card_union_add_card_inter L1 L2
  omega

/-- The Levi (bipartite incidence) simple graph of $B$ on `P ⊕ L`. -/
def leviGraph (B : RegularBipartiteIncidence P L r) : SimpleGraph (P ⊕ L) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inr l => B.inc x l
    | Sum.inr l, Sum.inl x => B.inc x l
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

/-- Induced subgraph of `leviGraph B` on surviving vertices reaches exact degree `r - s` and
preserves `egirth` ($\mathrm{egirth} \ge \mathrm{egirth}(\text{Levi}(B))$). -/
def excisedLeviGraph (B : RegularBipartiteIncidence P L r)
    (P0 : Finset P) (L0 : Finset L) :
    SimpleGraph ({x : P // x ∉ P0} ⊕ {l : L // l ∉ L0}) :=
  (leviGraph B).comap (Sum.map Subtype.val Subtype.val)

theorem excisedLeviGraph_girth_ge (B : RegularBipartiteIncidence P L r)
    (P0 : Finset P) (L0 : Finset L) :
    (leviGraph B).egirth ≤ (excisedLeviGraph B P0 L0).egirth := by
  have hinj : Function.Injective (Sum.map (Subtype.val : {x : P // x ∉ P0} → P)
      (Subtype.val : {l : L // l ∉ L0} → L)) :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  let emb : excisedLeviGraph B P0 L0 ↪g leviGraph B :=
    { toFun := Sum.map Subtype.val Subtype.val
      inj' := hinj
      map_rel_iff' := Iff.rfl }
  exact emb.isContained.egirth_le

end Structures

section PolynomialIdentities

/-- **Theorem 2 Algebraic Order Identity (Hyperbolic-Hyperplane Superposition in $\mathsf{H}(q)$)**:
Subtracting $|\mathcal{L}_1| = q^4 + 3q^3 + q^2 + q + 1$ and $|\mathcal{L}_{H^+}| = q^3 + 2q^2 + 2q + 1$
with intersection $(q + 1)^2 = q^2 + 2q + 1$ from $|\mathcal{L}(\mathsf{H}(q))| = \sum_{i=0}^5 q^i$
leaves exact surviving order $2(q^5 - 3q^3 - q^2)$, strictly improving Bamberg–Bishnoi–Royle's
$2(q^5 - 3q^3)$ by $2q^2$ vertices for all $q > 0$. -/
theorem theorem2_hyperbolic_order_identity (q : ℤ) :
    2 * ((q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) -
      ((q ^ 4 + 3 * q ^ 3 + q ^ 2 + q + 1) + (q ^ 3 + 2 * q ^ 2 + 2 * q + 1) - (q + 1) ^ 2)) =
    2 * (q ^ 5 - 3 * q ^ 3 - q ^ 2) := by
  ring

/-- **Theorem 3 Algebraic Order Identity (Tits Self-Duality Superposition in $\mathsf{H}(3^e)$)**:
Combining $|\mathcal{L}_1| = q^4 + 3q^3 + q^2 + q + 1$ and Tits-dual $|\mathcal{L}_2| = 3q^3 + 3q^2 + q + 1$
with intersection $3q^2 + 12q + 1$ in $\mathsf{H}(q)$ ($q = 3^e, e \ge 1$) yields
$|\mathcal{L}_1 \cup \mathcal{L}_2| = q^4 + 6q^3 + q^2 - 10q + 1$ and exact surviving order
$2(q^5 - 5q^3 + 11q)$. -/
theorem theorem3_tits_duality_order_identity (q : ℤ) :
    2 * ((q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) -
      ((q ^ 4 + 3 * q ^ 3 + q ^ 2 + q + 1) + (3 * q ^ 3 + 3 * q ^ 2 + q + 1) -
        (3 * q ^ 2 + 12 * q + 1))) =
    2 * (q ^ 5 - 5 * q ^ 3 + 11 * q) := by
  ring

end PolynomialIdentities

end CageProblem
