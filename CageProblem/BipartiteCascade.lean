module

public import CageProblem.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Constructive Bipartite & Even-Degree Splicing Operations

This module formalizes the constructive graph-splicing operations that realize exact-girth
witnesses from bipartite $(k, 2d)$-graphs (such as $\mathsf{H}(q)$, $H_1(q)$, and bipartite
$\mathrm{PGL}(2, p)$ Cayley graphs):

1. **Single-vertex matching splice (`vertexSpliceGraph`)**: given a $k$-regular graph $G$ with
   $\mathrm{egirth}(G) \ge 4$ and a fixed-point-free involution $\mu$ on $N_G(v_0)$, deleting $v_0$
   and adding the matched edges $\{x, \mu(x)\}$ yields an explicit $k$-regular simple graph on
   $|V| - 1$ vertices.
2. **Bipartite edge-bijection splice (`bipartiteEdgeSpliceGraph`)**: given a $k$-regular bipartite
   graph $G$ (`IsBipartiteColoring G col`) with $\mathrm{egirth}(G) \ge 5$, an edge $\{u_0, v_0\}$,
   and any bijection $M : N_G(v_0) \setminus \{u_0\} \simeq N_G(u_0) \setminus \{v_0\}$, deleting
   both $u_0$ and $v_0$ and adding the matched edges $\{x, M(x)\}$ yields an explicit **bipartite**
   $k$-regular simple graph on $|V| - 2$ vertices.
-/

@[expose] public section

namespace CageProblem

open SimpleGraph

section ShortCycleObstructions

variable {V : Type*} (G : SimpleGraph V)

/-- A triangle in `G` forces `G.egirth ≤ 3`. -/
lemma egirth_le_three_of_triangle {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    G.egirth ≤ 3 := by
  classical
  have hc : ¬ G.CliqueFree 3 := fun h => h {u, v, w} (is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩)
  calc G.egirth ≤ (⊤ : SimpleGraph (Fin 3)).egirth :=
        ((not_cliqueFree_iff_top_isContained 3).mp hc).egirth_le
    _ = 3 := egirth_top (by simp)

/-- Four pairwise-distinct vertices forming a 4-cycle in `G` force `G.egirth ≤ 4`. -/
lemma egirth_le_four_of_quad {u₀ v₀ x y : V}
    (h01 : G.Adj u₀ v₀) (h12 : G.Adj v₀ x) (h23 : G.Adj x y) (h30 : G.Adj y u₀)
    (hux : u₀ ≠ x) (hvy : v₀ ≠ y) :
    G.egirth ≤ 4 := by
  let f : Fin 4 → V := fun i =>
    if i.1 = 0 then u₀ else if i.1 = 1 then v₀ else if i.1 = 2 then x else y
  have hfinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hfhom : ∀ {a b : Fin 4}, (cycleGraph 4).Adj a b → G.Adj (f a) (f b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [cycleGraph_adj, Fin.isValue, or_self] at hab
    all_goals try contradiction
    all_goals dsimp [f]
    · exact h01
    · exact h30.symm
    · exact h01.symm
    · exact h12
    · exact h12.symm
    · exact h23
    · exact h30
    · exact h23.symm
  have hcont : cycleGraph 4 ⊑ G := ⟨⟨⟨f, hfhom⟩, hfinj⟩⟩
  obtain ⟨v, p, hpCyc, hpLen⟩ := (cycleGraph_isContained_iff (by omega)).mp hcont
  calc G.egirth ≤ p.length := hpCyc.egirth_le_length
    _ = 4 := by exact_mod_cast hpLen

end ShortCycleObstructions

section VertexSplice

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Single-vertex matching splice: delete `v₀` and join pairs of `N_G(v₀)` matched by fixed-point-free
involution `μ`. -/
def vertexSpliceGraph (v₀ : V)
    (μ : {x : V // G.Adj v₀ x} → {x : V // G.Adj v₀ x})
    (hinv : ∀ x, μ (μ x) = x) (hfp : ∀ x, μ x ≠ x) :
    SimpleGraph {w : V // w ≠ v₀} where
  Adj a b := G.Adj a.1 b.1 ∨
    ∃ (ha : G.Adj v₀ a.1) (hb : G.Adj v₀ b.1), μ ⟨a.1, ha⟩ = ⟨b.1, hb⟩
  symm := ⟨by
    rintro a b (hab | ⟨ha, hb, hμ⟩)
    · exact Or.inl hab.symm
    · refine Or.inr ⟨hb, ha, ?_⟩
      rw [← hμ, hinv]⟩
  loopless := ⟨by
    rintro a (haa | ⟨ha, _, hμ⟩)
    · exact G.loopless.irrefl a.1 haa
    · exact hfp ⟨a.1, ha⟩ hμ⟩

/-- **Even-Degree Vertex-Splice Regularity Theorem**:
If `G` is `k`-regular with `4 ≤ G.egirth`, then `vertexSpliceGraph G v₀ μ` has order `|V| - 1`
and exact degree `k` at every vertex. -/
theorem vertexSpliceGraph_regular {k : ℕ} (v₀ : V)
    (hreg : ∀ v : V, (G.neighborSet v).ncard = k)
    (hgirth : (4 : ℕ∞) ≤ G.egirth)
    (μ : {x : V // G.Adj v₀ x} → {x : V // G.Adj v₀ x})
    (hinv : ∀ x, μ (μ x) = x) (hfp : ∀ x, μ x ≠ x) :
    Fintype.card {w : V // w ≠ v₀} = Fintype.card V - 1 ∧
    ∀ w : {w : V // w ≠ v₀}, ((vertexSpliceGraph G v₀ μ hinv hfp).neighborSet w).ncard = k := by
  classical
  refine ⟨by simp [Fintype.card_subtype_compl], ?_⟩
  intro w
  let G' := vertexSpliceGraph G v₀ μ hinv hfp
  have hdegG : (G.neighborFinset w.1).card = k := by
    rw [card_neighborFinset_eq_degree, ← ncard_neighborSet_eq_degree, hreg]
  rw [ncard_neighborSet_eq_degree, ← card_neighborFinset_eq_degree]
  change (G'.neighborFinset w).card = k
  by_cases hw : G.Adj v₀ w.1
  · let uSub := μ ⟨w.1, hw⟩
    let u : {z : V // z ≠ v₀} := ⟨uSub.1, uSub.2.ne.symm⟩
    have hnotAdj : ¬ G.Adj w.1 u.1 := by
      intro hwu
      have h3 := egirth_le_three_of_triangle G hw uSub.2 hwu
      exact absurd (hgirth.trans h3) (by decide)
    have heq :
        (G'.neighborFinset w).map ⟨Subtype.val, Subtype.val_injective⟩ =
        insert u.1 ((G.neighborFinset w.1).erase v₀) := by
      ext z
      simp only [Finset.mem_map, mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨zSub, hzAdj, rfl⟩
        rcases hzAdj with hGz | ⟨hw', hz', hμ⟩
        · exact Or.inr ⟨zSub.2, hGz⟩
        · left
          have : (⟨w.1, hw'⟩ : {x : V // G.Adj v₀ x}) = ⟨w.1, hw⟩ := rfl
          rw [this] at hμ
          exact (congrArg Subtype.val hμ).symm
      · rintro (rfl | ⟨hzne, hGz⟩)
        · refine ⟨u, Or.inr ⟨hw, uSub.2, rfl⟩, rfl⟩
        · exact ⟨⟨z, hzne⟩, Or.inl hGz, rfl⟩
    have hc1 := congrArg Finset.card heq
    rw [Finset.card_map] at hc1
    have hu_not_mem : u.1 ∉ (G.neighborFinset w.1).erase v₀ := by
      simp [mem_neighborFinset, hnotAdj]
    have hv0_mem : v₀ ∈ G.neighborFinset w.1 := by
      simpa [mem_neighborFinset] using hw.symm
    rw [Finset.card_insert_of_notMem hu_not_mem, Finset.card_erase_of_mem hv0_mem, hdegG] at hc1
    have hkpos : 1 ≤ k := by
      rw [← hdegG]
      exact Finset.card_pos.mpr ⟨v₀, hv0_mem⟩
    omega
  · have heq :
        (G'.neighborFinset w).map ⟨Subtype.val, Subtype.val_injective⟩ = G.neighborFinset w.1 := by
      ext z
      simp only [Finset.mem_map, mem_neighborFinset, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨zSub, hzAdj, rfl⟩
        rcases hzAdj with hGz | ⟨hw', _, _⟩
        · exact hGz
        · exact absurd hw' hw
      · intro hGz
        have hzne : z ≠ v₀ := by
          rintro rfl
          exact hw hGz.symm
        exact ⟨⟨z, hzne⟩, Or.inl hGz, rfl⟩
    have hc1 := congrArg Finset.card heq
    rwa [Finset.card_map, hdegG] at hc1

end VertexSplice

section BipartiteEdgeSplice

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Proper 2-coloring witness for a bipartite simple graph. -/
def IsBipartiteColoring (G : SimpleGraph V) (col : V → Bool) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → col u ≠ col v

omit [Fintype V] [DecidableEq V] in
lemma IsBipartiteColoring.col_eq_of_two_step {G : SimpleGraph V} {col : V → Bool}
    (hcol : IsBipartiteColoring G col) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) :
    col a = col c := by
  have h1 := hcol hab
  have h2 := hcol hbc
  cases ha : col a <;> cases hb : col b <;> cases hc : col c <;> simp_all

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Bipartite edge-bijection splice: delete endpoints `u₀, v₀` of an edge `G.Adj u₀ v₀` and match
`N_G(v₀) \ {u₀}` bijectively to `N_G(u₀) \ {v₀}` via `M`. -/
def bipartiteEdgeSpliceGraph {col : V → Bool} (hcol : IsBipartiteColoring G col)
    {u₀ v₀ : V} (he : G.Adj u₀ v₀)
    (M : {x : V // G.Adj v₀ x ∧ x ≠ u₀} ≃ {y : V // G.Adj u₀ y ∧ y ≠ v₀}) :
    SimpleGraph {w : V // w ≠ u₀ ∧ w ≠ v₀} where
  Adj a b := G.Adj a.1 b.1 ∨
    (∃ (ha : G.Adj v₀ a.1 ∧ a.1 ≠ u₀) (hb : G.Adj u₀ b.1 ∧ b.1 ≠ v₀), M ⟨a.1, ha⟩ = ⟨b.1, hb⟩) ∨
    (∃ (hb : G.Adj v₀ b.1 ∧ b.1 ≠ u₀) (ha : G.Adj u₀ a.1 ∧ a.1 ≠ v₀), M ⟨b.1, hb⟩ = ⟨a.1, ha⟩)
  symm := ⟨by
    rintro a b (hab | h1 | h2)
    · exact Or.inl hab.symm
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)⟩
  loopless := ⟨by
    rintro a (haa | ⟨ha, hb, _⟩ | ⟨hb, ha, _⟩)
    · exact G.loopless.irrefl a.1 haa
    · have hcu : col a.1 = col u₀ := (hcol.col_eq_of_two_step he ha.1).symm
      have hcv : col a.1 = col v₀ := (hcol.col_eq_of_two_step he.symm hb.1).symm
      exact hcol he (hcu.symm.trans hcv)
    · have hcu : col a.1 = col u₀ := (hcol.col_eq_of_two_step he hb.1).symm
      have hcv : col a.1 = col v₀ := (hcol.col_eq_of_two_step he.symm ha.1).symm
      exact hcol he (hcu.symm.trans hcv)⟩

/-- **Bipartite Edge-Splice Theorem**:
If `G` is `k`-regular, bipartite (`IsBipartiteColoring G col`), and satisfies `5 ≤ G.egirth`, then
for any edge `he : G.Adj u₀ v₀` and bijection `M`, `bipartiteEdgeSpliceGraph` is **still bipartite**,
has exact order `|V| - 2` (for `2 ≤ |V|`), and has **exact degree `k`** at every surviving vertex. -/
theorem bipartiteEdgeSpliceGraph_regular_and_bipartite {k : ℕ} {col : V → Bool}
    (hcol : IsBipartiteColoring G col)
    (hreg : ∀ v : V, (G.neighborSet v).ncard = k)
    (hgirth : (5 : ℕ∞) ≤ G.egirth)
    {u₀ v₀ : V} (he : G.Adj u₀ v₀)
    (M : {x : V // G.Adj v₀ x ∧ x ≠ u₀} ≃ {y : V // G.Adj u₀ y ∧ y ≠ v₀}) :
    IsBipartiteColoring (bipartiteEdgeSpliceGraph G hcol he M) (fun w => col w.1) ∧
    Fintype.card {w : V // w ≠ u₀ ∧ w ≠ v₀} + 2 = Fintype.card V ∧
    ∀ w : {w : V // w ≠ u₀ ∧ w ≠ v₀},
      ((bipartiteEdgeSpliceGraph G hcol he M).neighborSet w).ncard = k := by
  classical
  let G' := bipartiteEdgeSpliceGraph G hcol he M
  refine ⟨?_, ?_, ?_⟩
  · rintro a b (hab | ⟨ha, hb, _⟩ | ⟨hb, ha, _⟩)
    · exact hcol hab
    · dsimp only
      have hca : col a.1 = col u₀ := (hcol.col_eq_of_two_step he ha.1).symm
      have hcb : col b.1 = col v₀ := (hcol.col_eq_of_two_step he.symm hb.1).symm
      rw [hca, hcb]; exact hcol he
    · dsimp only
      have hcb : col b.1 = col u₀ := (hcol.col_eq_of_two_step he hb.1).symm
      have hca : col a.1 = col v₀ := (hcol.col_eq_of_two_step he.symm ha.1).symm
      rw [hca, hcb]; exact (hcol he).symm
  · have hpair : ({u₀, v₀} : Finset V).card = 2 := Finset.card_pair he.ne
    have heq : (Finset.univ.filter (fun w : V => w ≠ u₀ ∧ w ≠ v₀)) = Finset.univ \ {u₀, v₀} := by
      ext w; simp [not_or]
    have hcard : Fintype.card {w : V // w ≠ u₀ ∧ w ≠ v₀} =
        (Finset.univ.filter (fun w : V => w ≠ u₀ ∧ w ≠ v₀)).card := Fintype.card_of_subtype _ (by simp)
    rw [hcard, heq]
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({u₀, v₀} : Finset V))
    simpa [hpair] using hs
  · intro w
    have hdegG : (G.neighborFinset w.1).card = k := by
      rw [card_neighborFinset_eq_degree, ← ncard_neighborSet_eq_degree, hreg]
    rw [ncard_neighborSet_eq_degree, ← card_neighborFinset_eq_degree]
    change (G'.neighborFinset w).card = k
    have hnotBoth : ¬ (G.Adj v₀ w.1 ∧ G.Adj u₀ w.1) := by
      rintro ⟨hvw, huw⟩
      have hcu : col w.1 = col u₀ := (hcol.col_eq_of_two_step he hvw).symm
      exact hcol huw hcu.symm
    by_cases hvw : G.Adj v₀ w.1
    · have hnotuw : ¬ G.Adj u₀ w.1 := fun huw => hnotBoth ⟨hvw, huw⟩
      let ySub := M ⟨w.1, ⟨hvw, w.2.1⟩⟩
      let y : {z : V // z ≠ u₀ ∧ z ≠ v₀} := ⟨ySub.1, ⟨ySub.2.1.ne.symm, ySub.2.2⟩⟩
      have hnotGwy : ¬ G.Adj w.1 y.1 := by
        intro hwy
        have h4 := egirth_le_four_of_quad G he hvw hwy ySub.2.1.symm w.2.1.symm ySub.2.2.symm
        exact absurd (hgirth.trans h4) (by decide)
      have heq :
          (G'.neighborFinset w).map ⟨Subtype.val, Subtype.val_injective⟩ =
          insert y.1 ((G.neighborFinset w.1).erase v₀) := by
        ext z
        simp only [Finset.mem_map, mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨zSub, hzAdj, rfl⟩
          rcases hzAdj with hGz | ⟨hw', hz', hM⟩ | ⟨hz', hw', _⟩
          · exact Or.inr ⟨zSub.2.2, hGz⟩
          · left
            have : (⟨w.1, hw'⟩ : {x : V // G.Adj v₀ x ∧ x ≠ u₀}) = ⟨w.1, ⟨hvw, w.2.1⟩⟩ := rfl
            rw [this] at hM
            exact (congrArg Subtype.val hM).symm
          · exact absurd hw'.1 hnotuw
        · rintro (rfl | ⟨hzne_v0, hGz⟩)
          · exact ⟨y, Or.inr (Or.inl ⟨⟨hvw, w.2.1⟩, ySub.2, rfl⟩), rfl⟩
          · have hzne_u0 : z ≠ u₀ := by rintro rfl; exact hnotuw hGz.symm
            exact ⟨⟨z, ⟨hzne_u0, hzne_v0⟩⟩, Or.inl hGz, rfl⟩
      have hc1 := congrArg Finset.card heq
      rw [Finset.card_map] at hc1
      have hy_not_mem : y.1 ∉ (G.neighborFinset w.1).erase v₀ := by
        simp [mem_neighborFinset, hnotGwy]
      have hv0_mem : v₀ ∈ G.neighborFinset w.1 := by simpa [mem_neighborFinset] using hvw.symm
      rw [Finset.card_insert_of_notMem hy_not_mem, Finset.card_erase_of_mem hv0_mem, hdegG] at hc1
      have hkpos : 1 ≤ k := by rw [← hdegG]; exact Finset.card_pos.mpr ⟨v₀, hv0_mem⟩
      omega
    · by_cases huw : G.Adj u₀ w.1
      · let xSub := M.symm ⟨w.1, ⟨huw, w.2.2⟩⟩
        let x : {z : V // z ≠ u₀ ∧ z ≠ v₀} := ⟨xSub.1, ⟨xSub.2.2, xSub.2.1.ne.symm⟩⟩
        have hnotGwx : ¬ G.Adj w.1 x.1 := by
          intro hwx
          have h4 := egirth_le_four_of_quad G he xSub.2.1 hwx.symm huw.symm xSub.2.2.symm w.2.2.symm
          exact absurd (hgirth.trans h4) (by decide)
        have heq :
            (G'.neighborFinset w).map ⟨Subtype.val, Subtype.val_injective⟩ =
            insert x.1 ((G.neighborFinset w.1).erase u₀) := by
          ext z
          simp only [Finset.mem_map, mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨zSub, hzAdj, rfl⟩
            rcases hzAdj with hGz | ⟨hw', _, _⟩ | ⟨hz', hw', hM⟩
            · exact Or.inr ⟨zSub.2.1, hGz⟩
            · exact absurd hw'.1 hvw
            · left
              have hMsym : M.symm ⟨w.1, hw'⟩ = ⟨zSub.1, hz'⟩ := M.symm_apply_eq.mpr hM.symm
              have : (⟨w.1, hw'⟩ : {y : V // G.Adj u₀ y ∧ y ≠ v₀}) = ⟨w.1, ⟨huw, w.2.2⟩⟩ := rfl
              rw [this] at hMsym
              exact (congrArg Subtype.val hMsym).symm
          · rintro (rfl | ⟨hzne_u0, hGz⟩)
            · refine ⟨x, Or.inr (Or.inr ⟨xSub.2, ⟨huw, w.2.2⟩, ?_⟩), rfl⟩
              exact M.apply_symm_apply _
            · have hzne_v0 : z ≠ v₀ := by rintro rfl; exact hvw hGz.symm
              exact ⟨⟨z, ⟨hzne_u0, hzne_v0⟩⟩, Or.inl hGz, rfl⟩
        have hc1 := congrArg Finset.card heq
        rw [Finset.card_map] at hc1
        have hx_not_mem : x.1 ∉ (G.neighborFinset w.1).erase u₀ := by
          simp [mem_neighborFinset, hnotGwx]
        have hu0_mem : u₀ ∈ G.neighborFinset w.1 := by simpa [mem_neighborFinset] using huw.symm
        rw [Finset.card_insert_of_notMem hx_not_mem, Finset.card_erase_of_mem hu0_mem, hdegG] at hc1
        have hkpos : 1 ≤ k := by rw [← hdegG]; exact Finset.card_pos.mpr ⟨u₀, hu0_mem⟩
        omega
      · have heq :
            (G'.neighborFinset w).map ⟨Subtype.val, Subtype.val_injective⟩ = G.neighborFinset w.1 := by
          ext z
          simp only [Finset.mem_map, mem_neighborFinset, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨zSub, hzAdj, rfl⟩
            rcases hzAdj with hGz | ⟨hw', _, _⟩ | ⟨_, hw', _⟩
            · exact hGz
            · exact absurd hw'.1 hvw
            · exact absurd hw'.1 huw
          · intro hGz
            have hzu : z ≠ u₀ := by rintro rfl; exact huw hGz.symm
            have hzv : z ≠ v₀ := by rintro rfl; exact hvw hGz.symm
            exact ⟨⟨z, ⟨hzu, hzv⟩⟩, Or.inl hGz, rfl⟩
        have hc1 := congrArg Finset.card heq
        rwa [Finset.card_map, hdegG] at hc1

end BipartiteEdgeSplice

end CageProblem
