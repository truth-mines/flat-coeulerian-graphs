module

public import FlatCoEulerianGraphs.Defs
public import FlatCoEulerianGraphs.Structure
public import FlatCoEulerianGraphs.BipartiteBlocks

/-!
# `𝔽₂`-Rank Bounds and Block-Sum Identities for Flat Co-Eulerian Graphs

This module develops the `𝔽₂`-linear rank bounds and local-block incidence identities for flat
co-Eulerian graphs (studying Conjecture 4.7 of Shahn Majid, *Quantum Riemannian geometries on
graphs over `𝔽₂`*, `arXiv:2611.39915v1`):

* **Column-space and block-sum definitions**: `colVec`, `colSpace`, `nbrSpan`, `blockSumVec`.
* **Neighbour-column linear independence and exclusion**:
  `IsFlatCoEulerian.nbrCol_linear_relation_const` shows that the only linear relation among the
  columns of `N(x)` is the all-ones sum; `IsFlatCoEulerian.colVec_not_mem_nbrSpan_of_not_adj`
  shows that no column of a non-neighbour (nor `x` itself) lies in `nbrSpan G x`.
* **Block-sum vectors**: `IsFlatCoEulerian.blockSumVec_mem_colSpace` and
  `IsFlatCoEulerian.blockSumVec_apply`.
* **Rank-nullity lower bounds and diameter-two tightness**:
  `IsFlatCoEulerian.rank_ge_deg_add_localBlockCount_sub_two` proves
  `r + localBlockCount G x - 2 ≤ rank(A)`, and
  `IsFlatCoEulerian.distTwo_of_rank_eq_deg_add_localBlockCount_sub_two` shows that equality forces
  every non-neighbour `w ≠ x` to lie in `distTwo G x`.
* **Global odd-order bounds**: `IsFlatCoEulerian.odd_order_rank_ge_deg_add_two` and
  `IsFlatCoEulerian.odd_order_triangleFree_bound`.
* **Distinct common-neighbour sets and pair-touch parity**:
  `IsFlatCoEulerian.commonNeighbors_ne_of_ne` and `IsFlatCoEulerian.block_pair_touch_even`.
-/

set_option autoImplicit false

@[expose] public section

namespace FlatCoEulerianGraphs

open SimpleGraph
open scoped Matrix

section Definitions

variable {V : Type*}

/-- The `u`-th column of the `𝔽₂`-adjacency matrix of `G`. -/
abbrev colVec (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : V → ZMod 2 :=
  fun v => adjMatrixZ2 G v u

/-- The `𝔽₂`-span of the adjacency columns indexed by neighbours of `x`. -/
abbrev nbrSpan (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x : V) :
    Submodule (ZMod 2) (V → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun v : G.neighborFinset x => colVec G v.1)

/-- The `𝔽₂`-sum of adjacency columns over a finset `P` of vertices. -/
def blockSumVec (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) : V → ZMod 2 :=
  ∑ v ∈ P, colVec G v

end Definitions

section BasicLinearHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma not_odd_of_even_nat {n : ℕ} (he : Even n) (ho : Odd n) : False := by
  rcases he with ⟨a, ha⟩
  rcases ho with ⟨b, hb⟩
  omega

private lemma zmod2_mul_eq_one_iff (a b : ZMod 2) : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

lemma colVec_eq_mulVec_single (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    colVec G u = (adjMatrixZ2 G).mulVec (Pi.single u 1) := by
  ext v
  rw [Matrix.mulVec_single_one]
  rfl

lemma colVec_mem_colSpace (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    colVec G u ∈ colSpace G :=
  ⟨Pi.single u 1, (colVec_eq_mulVec_single G u).symm⟩

lemma nbrSpan_le_colSpace (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    nbrSpan G x ≤ colSpace G := by
  refine Submodule.span_le.mpr ?_
  rintro y ⟨v, rfl⟩
  exact colVec_mem_colSpace G v.1

omit [Fintype V] [DecidableEq V] in
lemma blockSumVec_apply_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (u : V) :
    blockSumVec G P u = ((P.filter (G.Adj u)).card : ZMod 2) := by
  simp only [blockSumVec, Finset.sum_apply, colVec, adjMatrixZ2_apply]
  rw [Finset.sum_boole]

lemma blockSumVec_eq_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) :
    blockSumVec G P = (adjMatrixZ2 G).mulVec (fun u => if u ∈ P then 1 else 0) := by
  ext v
  rw [blockSumVec_apply_eq_card]
  simp only [Matrix.mulVec, dotProduct, adjMatrixZ2_apply]
  have hterm : ∀ u : V,
      (if G.Adj v u then (1 : ZMod 2) else 0) * (if u ∈ P then 1 else 0) =
        if u ∈ P ∧ G.Adj v u then 1 else 0 := by
    intro u
    by_cases hadj : G.Adj v u <;> by_cases hmem : u ∈ P <;> simp [hadj, hmem]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  congr 2
  ext u
  simp

lemma sum_colVec_neighborFinset_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (heul : IsEulerian G) (hco : IsCoEulerian G) (x : V) :
    ∑ v ∈ G.neighborFinset x, colVec G v = 0 := by
  ext u
  change blockSumVec G (G.neighborFinset x) u = 0
  rw [blockSumVec_apply_eq_card]
  have hfilt : (G.neighborFinset x).filter (G.Adj u) = commonNeighbors G x u := by
    ext v
    simp
  rw [hfilt]
  by_cases hux : u = x
  · subst hux
    rw [commonNeighbors_self]
    exact (even_iff_natCast_zmod2_eq_zero _).mp (heul u)
  · exact (even_iff_natCast_zmod2_eq_zero _).mp (hco x u (Ne.symm hux))

lemma dotProduct_colSpace_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (heul : IsEulerian G) (hco : IsCoEulerian G)
    {y z : V → ZMod 2} (hy : y ∈ colSpace G) (hz : z ∈ colSpace G) :
    dotProduct y z = 0 := by
  rcases hy with ⟨a, rfl⟩
  rcases hz with ⟨b, rfl⟩
  have hsq := adjMatrixZ2_sq_eq_zero G heul hco
  calc dotProduct ((adjMatrixZ2 G).mulVecLin a) ((adjMatrixZ2 G).mulVecLin b)
      = ∑ v : V, (∑ u : V, adjMatrixZ2 G v u * a u) * (∑ w : V, adjMatrixZ2 G v w * b w) := rfl
    _ = ∑ u : V, a u * ∑ w : V, (adjMatrixZ2 G * adjMatrixZ2 G) u w * b w := by
        have hexp :
            (∑ v : V, (∑ u : V, adjMatrixZ2 G v u * a u) * (∑ w : V, adjMatrixZ2 G v w * b w)) =
              ∑ v : V, ∑ u : V, ∑ w : V, a u * (adjMatrixZ2 G u v * adjMatrixZ2 G v w) * b w := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hsymm : adjMatrixZ2 G v u = adjMatrixZ2 G u v := by
            simp [adjMatrixZ2_apply, G.adj_comm]
          rw [hsymm]
          ring
        rw [hexp, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
    _ = 0 := by simp [hsq]

private def nbrColMap (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.neighborFinset x → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun c := ∑ v : G.neighborFinset x, c v • colVec G v.1
  map_add' c d := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

private lemma range_nbrColMap_eq_nbrSpan (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    LinearMap.range (nbrColMap G x) = nbrSpan G x := by
  apply le_antisymm
  · rintro y ⟨c, rfl⟩
    refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ (c v) ?_
    exact Submodule.subset_span ⟨v, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro y ⟨v, rfl⟩
    refine ⟨Pi.single v 1, ?_⟩
    change ∑ w : G.neighborFinset x,
      (Pi.single v (1 : ZMod 2) : G.neighborFinset x → ZMod 2) w • colVec G w.1 = colVec G v.1
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hwv
      simp [Pi.single_eq_of_ne hwv]
    · intro hv_not
      exact (hv_not (Finset.mem_univ v)).elim

omit [Fintype V] [DecidableEq V] in
private lemma sum_smul_colVec_eq_blockSumVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (c : V → ZMod 2) :
    (∑ v ∈ A, c v • colVec G v) = blockSumVec G (A.filter fun v => c v = 1) := by
  ext u
  simp only [blockSumVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases zmod2_eq_zero_or_one (c v) with hzero | hone
  · simp [hzero]
  · simp [hone]

end BasicLinearHelpers

section CoreLinearLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every `𝔽₂`-linear relation among the adjacency columns indexed by `N(x)` in a flat co-Eulerian
graph has constant coefficients on `N(x)`. -/
theorem IsFlatCoEulerian.nbrCol_linear_relation_const
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) (_heul : IsEulerian G)
    {x : V} {c : V → ZMod 2}
    (hsum : ∑ v ∈ G.neighborFinset x, c v • colVec G v = 0) :
    ∀ y ∈ G.neighborFinset x, ∀ z ∈ G.neighborFinset x, c y = c z := by
  set S : Finset V := (G.neighborFinset x).filter (fun v => c v = 1)
  have hS_zero : blockSumVec G S = 0 := by
    rw [← sum_smul_colVec_eq_blockSumVec, hsum]
  have hS_even : ∀ u : V, ((S.filter (G.Adj u)).card : ZMod 2) = 0 := by
    intro u
    rw [← blockSumVec_apply_eq_card, hS_zero, Pi.zero_apply]
  have hS_card_even : (S.card : ZMod 2) = 0 := by
    have hfilt : S.filter (G.Adj x) = S := by
      ext v
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hvS
      exact (SimpleGraph.mem_neighborFinset G x v).mp (Finset.mem_filter.mp hvS).1
    rw [← hfilt]
    exact hS_even x
  have hno_split : ∀ y ∈ S, ∀ z ∈ G.neighborFinset x, z ∉ S → False := by
    intro y hyS z hz_nbr hz_not
    have hy_nbr : y ∈ G.neighborFinset x := (Finset.mem_filter.mp hyS).1
    have hyz : y ≠ z := fun h => hz_not (h ▸ hyS)
    have hxy : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp hy_nbr
    have hxz : G.Adj x z := (SimpleGraph.mem_neighborFinset G x z).mp hz_nbr
    let W := commonNeighbors G y z
    have hdouble_zero :
        (∑ u ∈ W, ∑ v ∈ S, if G.Adj u v then (1 : ZMod 2) else 0) = 0 := by
      have hinner : ∀ u ∈ W, (∑ v ∈ S, if G.Adj u v then (1 : ZMod 2) else 0) = 0 := by
        intro u _
        rw [Finset.sum_boole]
        exact hS_even u
      rw [Finset.sum_congr rfl hinner, Finset.sum_const_zero]
    have hdouble_one :
        (∑ u ∈ W, ∑ v ∈ S, if G.Adj u v then (1 : ZMod 2) else 0) = 1 := by
      rw [Finset.sum_comm]
      have hinner : ∀ v ∈ S,
          (∑ u ∈ W, if G.Adj u v then (1 : ZMod 2) else 0) =
            1 + (if v = y then (1 : ZMod 2) else 0) := by
        intro v hvS
        have hv_nbr : v ∈ G.neighborFinset x := (Finset.mem_filter.mp hvS).1
        have hxv : G.Adj x v := (SimpleGraph.mem_neighborFinset G x v).mp hv_nbr
        have hfilt : W.filter (fun u => G.Adj u v) = tripleNeighbors G y z v := by
          ext u
          simp [W, G.adj_comm u v, and_assoc]
        rw [Finset.sum_boole, hfilt]
        by_cases hvy : v = y
        · subst hvy
          have hself : tripleNeighbors G v z v = commonNeighbors G v z := by
            ext u; simp; tauto
          rw [hself, (even_iff_natCast_zmod2_eq_zero _).mp (hflat.1 v z hyz), ite_eq_left rfl]
          decide
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvS)
          have hx_triple : x ∈ tripleNeighbors G y z v :=
            mem_tripleNeighbors.mpr ⟨hxy.symm, hxz.symm, hxv.symm⟩
          have hodd := hflat.odd_tripleNeighbors hyz (Ne.symm hvy) (Ne.symm hvz) ⟨x, hx_triple⟩
          rw [(odd_iff_natCast_zmod2_eq_one _).mp hodd, ite_eq_right hvy, add_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      simp [hyS, hS_card_even]
    rw [hdouble_zero] at hdouble_one
    exact absurd hdouble_one (by decide)
  intro y hy z hz
  rcases zmod2_eq_zero_or_one (c y) with hyZero | hyOne <;>
    rcases zmod2_eq_zero_or_one (c z) with hzZero | hzOne
  · rw [hyZero, hzZero]
  · exfalso
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hz, hzOne⟩
    have hy_not : y ∉ S := by simp [S, hyZero]
    exact hno_split z hzS y hy hy_not
  · exfalso
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨hy, hyOne⟩
    have hz_not : z ∉ S := by simp [S, hzZero]
    exact hno_split y hyS z hz hz_not
  · rw [hyOne, hzOne]

/-- In an Eulerian flat co-Eulerian graph, if `x` and `w` have nonempty neighbourhoods and are not
adjacent, then the column `colVec G w` does not lie in `nbrSpan G x`. -/
theorem IsFlatCoEulerian.colVec_not_mem_nbrSpan_of_not_adj
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) (heul : IsEulerian G)
    {x w : V} (_hx : (G.neighborFinset x).Nonempty) (hw : (G.neighborFinset w).Nonempty)
    (hnadj : ¬ G.Adj x w) :
    colVec G w ∉ nbrSpan G x := by
  intro hmem
  rw [← range_nbrColMap_eq_nbrSpan] at hmem
  rcases hmem with ⟨coeff, hcoeff⟩
  let extCoeff : V → ZMod 2 := fun v =>
    if hv : v ∈ G.neighborFinset x then coeff ⟨v, hv⟩ else 0
  have hsum_eq : ∑ v ∈ G.neighborFinset x, extCoeff v • colVec G v = colVec G w := by
    rw [← hcoeff]
    change ∑ v ∈ G.neighborFinset x, extCoeff v • colVec G v =
      ∑ v : G.neighborFinset x, coeff v • colVec G v.1
    rw [← Finset.sum_attach (G.neighborFinset x)]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [extCoeff, v.2, ↓reduceDIte]
  set S : Finset V := (G.neighborFinset x).filter (fun v => extCoeff v = 1)
  have hS_eq : blockSumVec G S = colVec G w := by
    rw [← sum_smul_colVec_eq_blockSumVec, hsum_eq]
  have hcol_ne_zero : colVec G w ≠ 0 := by
    intro hzero
    rcases hw with ⟨u, hu⟩
    have hwu : G.Adj w u := (SimpleGraph.mem_neighborFinset G w u).mp hu
    have hval := congr_fun hzero u
    simp only [colVec, adjMatrixZ2_apply, hwu.symm, ↓reduceIte, Pi.zero_apply] at hval
    exact absurd hval (by decide)
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty] at hS_eq
    have hzero : blockSumVec G (∅ : Finset V) = 0 := by simp [blockSumVec]
    exact hcol_ne_zero (hS_eq.symm.trans hzero)
  have hcomp_ne : (G.neighborFinset x \ S).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have hS_full : S = G.neighborFinset x :=
      Finset.Subset.antisymm (Finset.filter_subset _ _) hempty
    rw [hS_full] at hS_eq
    have hzero : blockSumVec G (G.neighborFinset x) = 0 :=
      sum_colVec_neighborFinset_eq_zero heul hflat.1 x
    exact hcol_ne_zero (hS_eq.symm.trans hzero)
  have hS_card_even : (S.card : ZMod 2) = 0 := by
    have hval := congr_fun hS_eq x
    rw [blockSumVec_apply_eq_card] at hval
    have hfilt : S.filter (G.Adj x) = S := by
      ext v
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hvS
      exact (SimpleGraph.mem_neighborFinset G x v).mp (Finset.mem_filter.mp hvS).1
    rw [hfilt] at hval
    simpa [colVec, adjMatrixZ2_apply, hnadj] using hval
  have hpair_bridge : ∀ y ∈ S, ∀ z ∈ G.neighborFinset x \ S,
      (tripleNeighbors G y z w).Nonempty := by
    intro y hyS z hzDiff
    have hy_nbr : y ∈ G.neighborFinset x := (Finset.mem_filter.mp hyS).1
    rcases Finset.mem_sdiff.mp hzDiff with ⟨hz_nbr, hz_not⟩
    have hyz : y ≠ z := fun h => hz_not (h ▸ hyS)
    have hxy : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp hy_nbr
    have hxz : G.Adj x z := (SimpleGraph.mem_neighborFinset G x z).mp hz_nbr
    let W := commonNeighbors G y z
    have hdouble_left :
        (∑ u ∈ W, ∑ v ∈ S, if G.Adj u v then (1 : ZMod 2) else 0) =
          ((tripleNeighbors G y z w).card : ZMod 2) := by
      have hinner : ∀ u ∈ W, (∑ v ∈ S, if G.Adj u v then (1 : ZMod 2) else 0) =
          if G.Adj u w then 1 else 0 := by
        intro u _
        rw [Finset.sum_boole, ← blockSumVec_apply_eq_card, hS_eq]
        rfl
      rw [Finset.sum_congr rfl hinner, Finset.sum_boole]
      congr 2
      ext u
      simp [W, G.adj_comm u w, and_assoc]
    have hdouble_right :
        (∑ u ∈ W, ∑ v ∈ S, if G.Adj u v then (1 : ZMod 2) else 0) = 1 := by
      rw [Finset.sum_comm]
      have hinner : ∀ v ∈ S,
          (∑ u ∈ W, if G.Adj u v then (1 : ZMod 2) else 0) =
            1 + (if v = y then (1 : ZMod 2) else 0) := by
        intro v hvS
        have hv_nbr : v ∈ G.neighborFinset x := (Finset.mem_filter.mp hvS).1
        have hxv : G.Adj x v := (SimpleGraph.mem_neighborFinset G x v).mp hv_nbr
        have hfilt : W.filter (fun u => G.Adj u v) = tripleNeighbors G y z v := by
          ext u
          simp [W, G.adj_comm u v, and_assoc]
        rw [Finset.sum_boole, hfilt]
        by_cases hvy : v = y
        · subst hvy
          have hself : tripleNeighbors G v z v = commonNeighbors G v z := by
            ext u; simp; tauto
          rw [hself, (even_iff_natCast_zmod2_eq_zero _).mp (hflat.1 v z hyz), ite_eq_left rfl]
          decide
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvS)
          have hx_triple : x ∈ tripleNeighbors G y z v :=
            mem_tripleNeighbors.mpr ⟨hxy.symm, hxz.symm, hxv.symm⟩
          have hodd := hflat.odd_tripleNeighbors hyz (Ne.symm hvy) (Ne.symm hvz) ⟨x, hx_triple⟩
          rw [(odd_iff_natCast_zmod2_eq_one _).mp hodd, ite_eq_right hvy, add_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      simp [hyS, hS_card_even]
    have htriple_one : ((tripleNeighbors G y z w).card : ZMod 2) = 1 :=
      hdouble_left.symm.trans hdouble_right
    have hne_zero : (tripleNeighbors G y z w).card ≠ 0 := by
      intro hzero
      rw [hzero, Nat.cast_zero] at htriple_one
      exact absurd htriple_one (by decide)
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero hne_zero)
  obtain ⟨ySeed, hySeed⟩ := hS_ne
  obtain ⟨zSeed, hzSeed⟩ := hcomp_ne
  obtain ⟨aSeed, haSeed⟩ := hpair_bridge ySeed hySeed zSeed hzSeed
  obtain ⟨hySeed_a, hzSeed_a, hw_a⟩ := mem_tripleNeighbors.mp haSeed
  have hySeed_nbr : ySeed ∈ G.neighborFinset x := (Finset.mem_filter.mp hySeed).1
  have hzSeed_nbr : zSeed ∈ G.neighborFinset x := (Finset.mem_sdiff.mp hzSeed).1
  have haSeed_nbr : aSeed ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w aSeed).mpr hw_a
  obtain ⟨L, R, hcomp, hySeed_L, haSeed_R⟩ :=
    exists_bipartiteComponent_of_edge hnadj hySeed_nbr haSeed_nbr hySeed_a
  have hzSeed_L : zSeed ∈ L :=
    hcomp.2.2.2.2.2.1 aSeed haSeed_R zSeed hzSeed_nbr hzSeed_a
  have hnbr_sub_L : G.neighborFinset x ⊆ L := by
    intro u hu_nbr
    by_cases huS : u ∈ S
    · obtain ⟨a, ha⟩ := hpair_bridge u huS zSeed hzSeed
      obtain ⟨hua, hza, hwa⟩ := mem_tripleNeighbors.mp ha
      have ha_R : a ∈ R :=
        hcomp.2.2.2.2.1 zSeed hzSeed_L a ((SimpleGraph.mem_neighborFinset G w a).mpr hwa) hza
      exact hcomp.2.2.2.2.2.1 a ha_R u hu_nbr hua
    · have huDiff : u ∈ G.neighborFinset x \ S := Finset.mem_sdiff.mpr ⟨hu_nbr, huS⟩
      obtain ⟨a, ha⟩ := hpair_bridge ySeed hySeed u huDiff
      obtain ⟨hya, hua, hwa⟩ := mem_tripleNeighbors.mp ha
      have ha_R : a ∈ R :=
        hcomp.2.2.2.2.1 ySeed hySeed_L a ((SimpleGraph.mem_neighborFinset G w a).mpr hwa) hya
      exact hcomp.2.2.2.2.2.1 a ha_R u hu_nbr hua
  have hL_eq : L = G.neighborFinset x := Finset.Subset.antisymm hcomp.1 hnbr_sub_L
  have hL_odd : Odd L.card := (hflat.bipartiteComponent_odd_square hnadj hcomp).2.2.2.2.1
  rw [hL_eq] at hL_odd
  exact not_odd_of_even_nat (heul x) hL_odd

/-- Every block-sum vector lies in the `𝔽₂`-column space of the adjacency matrix. -/
theorem IsFlatCoEulerian.blockSumVec_mem_colSpace
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (_hflat : IsFlatCoEulerian G) (P : Finset V) :
    blockSumVec G P ∈ colSpace G :=
  ⟨fun u => if u ∈ P then 1 else 0, (blockSumVec_eq_mulVec G P).symm⟩

/-- Pointwise evaluation of the block-sum vector of a canonical local block `P ∈ localBlocks G x`:
it evaluates to `1` at `x`, `0` on `N(x)`, and `1` at a non-neighbour `w ≠ x` precisely when `w`
has a neighbour in `P`. -/
theorem IsFlatCoEulerian.blockSumVec_apply
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x : V} {P : Finset V} (hP : P ∈ localBlocks G x) :
    blockSumVec G P x = 1 ∧
    (∀ v ∈ G.neighborFinset x, blockSumVec G P v = 0) ∧
    (∀ w : V, w ≠ x → ¬ G.Adj x w → (blockSumVec G P w = 1 ↔ (P.filter (G.Adj w)).Nonempty)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [blockSumVec_apply_eq_card]
    have hfilt : P.filter (G.Adj x) = P := by
      ext u
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro huP
      exact (SimpleGraph.mem_neighborFinset G x u).mp (localBlocks_subset_neighborFinset hP huP)
    rw [hfilt]
    exact (odd_iff_natCast_zmod2_eq_one _).mp (hflat.localBlocks_odd_card hP)
  · intro v hv
    rw [blockSumVec_apply_eq_card]
    exact (even_iff_natCast_zmod2_eq_zero _).mp (hflat.localBlocks_adj_even_in_nbr hP hv)
  · intro w hwx hnadj
    rw [blockSumVec_apply_eq_card]
    constructor
    · intro hone
      have hne_zero : (P.filter (G.Adj w)).card ≠ 0 := by
        intro hzero
        rw [hzero, Nat.cast_zero] at hone
        exact absurd hone (by decide)
      exact Finset.card_pos.mp (Nat.pos_of_ne_zero hne_zero)
    · intro hne
      have hne_zero : (P.filter (G.Adj w)).card ≠ 0 := Finset.card_ne_zero.mpr hne
      have hodd := (hflat.localBlocks_touch_zero_or_odd hwx hnadj hP).resolve_left hne_zero
      exact (odd_iff_natCast_zmod2_eq_one _).mp hodd

end CoreLinearLemmas

section RankNullityBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def blockParityMap (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    colSpace G →ₗ[ZMod 2] (localBlocks G x → ZMod 2) where
  toFun y P := ∑ u ∈ P.1, y.1 u
  map_add' _ _ := by
    ext P
    simp [Finset.sum_add_distrib]
  map_smul' c _ := by
    ext P
    simp [Finset.mul_sum]

private lemma finrank_nbrSpan_eq_deg_sub_one
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) (heul : IsEulerian G)
    {x : V} {r : ℕ} (hdeg : (G.neighborFinset x).card = r) (hr : 1 ≤ r) :
    Module.finrank (ZMod 2) (nbrSpan G x) = r - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨base, hbase⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x).card)
  let baseNbr : G.neighborFinset x := ⟨base, hbase⟩
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker (nbrColMap G x)) ≤ 1 := by
    let evalBase : LinearMap.ker (nbrColMap G x) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun c => c.1 baseNbr
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective evalBase := by
      intro cLeft cRight hEq
      ext v
      let extC : (G.neighborFinset x → ZMod 2) → (V → ZMod 2) := fun c u =>
        if hu : u ∈ G.neighborFinset x then c ⟨u, hu⟩ else 0
      have hconst : ∀ c : LinearMap.ker (nbrColMap G x), c.1 v = c.1 baseNbr := by
        intro c
        have hsum : ∑ u ∈ G.neighborFinset x, extC c.1 u • colVec G u = 0 := by
          have hker : nbrColMap G x c.1 = 0 := c.2
          rw [← hker]
          change ∑ u ∈ G.neighborFinset x, extC c.1 u • colVec G u =
            ∑ u : G.neighborFinset x, c.1 u • colVec G u.1
          rw [← Finset.sum_attach (G.neighborFinset x)]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [extC, u.2, ↓reduceDIte]
        have heq := hflat.nbrCol_linear_relation_const heul hsum v.1 v.2 base hbase
        simp only [extC, v.2, hbase, ↓reduceDIte] at heq
        exact heq
      rw [hconst cLeft, hconst cRight]
      exact hEq
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_self] at hle
  have hker_ge : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker (nbrColMap G x)) := by
    let onesNbr : G.neighborFinset x → ZMod 2 := fun _ => 1
    have hones_ker : onesNbr ∈ LinearMap.ker (nbrColMap G x) := by
      change ∑ v : G.neighborFinset x, (1 : ZMod 2) • colVec G v.1 = 0
      simp only [one_smul]
      rw [Finset.sum_coe_sort (G.neighborFinset x) (fun v => colVec G v)]
      exact sum_colVec_neighborFinset_eq_zero heul hflat.1 x
    let scaleOnes : ZMod 2 →ₗ[ZMod 2] LinearMap.ker (nbrColMap G x) :=
      { toFun := fun a => ⟨a • onesNbr, Submodule.smul_mem _ a hones_ker⟩
        map_add' := fun a b => by
          ext v; simp only [Submodule.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        map_smul' := fun a b => by
          ext v; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hinj : Function.Injective scaleOnes := by
      intro a b hEq
      have hval := congr_fun (congr_arg Subtype.val hEq) baseNbr
      simpa [scaleOnes, onesNbr] using hval
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_self] at hle
  have hrn := LinearMap.finrank_range_add_finrank_ker (nbrColMap G x)
  rw [range_nbrColMap_eq_nbrSpan, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hdeg] at hrn
  omega

private lemma nbrSub_le_ker_blockParityMap
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) (x : V) :
    (nbrSpan G x).comap (colSpace G).subtype ≤ LinearMap.ker (blockParityMap G x) := by
  intro y hy
  have hy_span : y.1 ∈ nbrSpan G x := hy
  rw [← range_nbrColMap_eq_nbrSpan] at hy_span
  rcases hy_span with ⟨c, hc⟩
  ext P
  change ∑ u ∈ P.1, y.1 u = 0
  rw [← hc]
  simp only [nbrColMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ v : G.neighborFinset x, (∑ u ∈ P.1, c v * colVec G v.1 u) = 0 := by
    intro v
    rw [← Finset.mul_sum]
    have hzero : (∑ u ∈ P.1, colVec G v.1 u) = 0 := by
      have hrew : (∑ u ∈ P.1, colVec G v.1 u) = ((P.1.filter (G.Adj v.1)).card : ZMod 2) := by
        simp only [colVec, adjMatrixZ2_apply, G.adj_comm _ v.1]
        rw [Finset.sum_boole]
      rw [hrew]
      exact (even_iff_natCast_zmod2_eq_zero _).mp (hflat.localBlocks_adj_even_in_nbr P.2 v.2)
    rw [hzero, mul_zero]
  rw [Finset.sum_congr rfl fun v _ => hinner v, Finset.sum_const_zero]

private lemma localBlockCount_sub_one_le_finrank_range_blockParityMap
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) (heul : IsEulerian G)
    {x : V} (hne : (G.neighborFinset x).Nonempty) :
    localBlockCount G x - 1 ≤
      Module.finrank (ZMod 2) (LinearMap.range (blockParityMap G x)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨seed, hseed⟩ := hne
  let baseBlock : localBlocks G x :=
    ⟨localBlock G x seed, Finset.mem_image.mpr ⟨seed, hseed, rfl⟩⟩
  set d := Module.finrank (ZMod 2) (LinearMap.range (blockParityMap G x))
  let basis := Module.finBasis (ZMod 2) (LinearMap.range (blockParityMap G x))
  let evalBasis : (localBlocks G x → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
    { toFun := fun a i => dotProduct a (basis i).1
      map_add' := fun a b => by ext i; simp [add_dotProduct]
      map_smul' := fun c a => by ext i; simp [smul_dotProduct] }
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker evalBasis) ≤ 1 := by
    let evalAtBase : LinearMap.ker evalBasis →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun a => a.1 baseBlock
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective evalAtBase := by
      intro aLeft aRight hEq
      have hconst : ∀ a : LinearMap.ker evalBasis, ∀ P : localBlocks G x, a.1 P = a.1 baseBlock := by
        intro a P
        have hdot_range : ∀ z : LinearMap.range (blockParityMap G x), dotProduct a.1 z.1 = 0 := by
          intro z
          have hrepr := basis.sum_repr z
          have hval : z.1 = ∑ i : Fin d, basis.repr z i • (basis i).1 := by
            have hsub := congr_arg (LinearMap.range (blockParityMap G x)).subtype hrepr.symm
            simpa only [Submodule.coe_subtype, map_sum, map_smul] using hsub
          rw [hval, dotProduct_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [dotProduct_smul, smul_eq_mul]
          have hi : dotProduct a.1 (basis i).1 = 0 := congr_fun a.2 i
          rw [hi, mul_zero]
        let liftCoeff : V → ZMod 2 := fun v =>
          if hv : localBlock G x v ∈ localBlocks G x then a.1 ⟨localBlock G x v, hv⟩ else 0
        have hsum_zero : ∑ v ∈ G.neighborFinset x, liftCoeff v • colVec G v = 0 := by
          ext w
          have hdot := hdot_range ⟨blockParityMap G x ⟨colVec G w, colVec_mem_colSpace G w⟩,
            ⟨⟨colVec G w, colVec_mem_colSpace G w⟩, rfl⟩⟩
          rw [Pi.zero_apply, ← hdot]
          have hbi : (∑ v ∈ G.neighborFinset x, liftCoeff v • colVec G v) w =
              ∑ Q ∈ localBlocks G x, ∑ v ∈ Q, liftCoeff v * colVec G v w := by
            rw [Finset.sum_apply, ← localBlocks_biUnion G x,
              Finset.sum_biUnion (localBlocks_pairwiseDisjoint G x)]
            rfl
          rw [hbi]
          change (∑ Q ∈ localBlocks G x, ∑ v ∈ Q, liftCoeff v * colVec G v w) =
            ∑ Q : localBlocks G x, a.1 Q * ∑ u ∈ Q.1, colVec G w u
          rw [← Finset.sum_attach (localBlocks G x)]
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hvQ => ?_
          have hblock_eq : localBlock G x v = Q.1 := by
            rcases Finset.mem_image.mp Q.2 with ⟨u, hu, hQu⟩
            rw [← hQu] at hvQ ⊢
            exact localBlock_eq_of_mem hu hvQ
          have hlift_eq : liftCoeff v = a.1 Q := by
            have hmem : localBlock G x v ∈ localBlocks G x := hblock_eq ▸ Q.2
            simp only [liftCoeff, hmem, ↓reduceDIte]
            exact congr_arg (fun B : localBlocks G x => a.1 B) (Subtype.ext hblock_eq)
          have hsymm : colVec G v w = colVec G w v := by
            simp [colVec, adjMatrixZ2_apply, G.adj_comm]
          rw [hlift_eq, hsymm]
        obtain ⟨uP, huP⟩ := localBlocks_nonempty P.2
        obtain ⟨uB, huB⟩ := localBlocks_nonempty baseBlock.2
        have hrel := hflat.nbrCol_linear_relation_const heul hsum_zero
          uP (localBlocks_subset_neighborFinset P.2 huP)
          uB (localBlocks_subset_neighborFinset baseBlock.2 huB)
        have hP_eq : liftCoeff uP = a.1 P := by
          rcases Finset.mem_image.mp P.2 with ⟨u, hu, hPu⟩
          have hb : localBlock G x uP = P.1 := by
            rw [← hPu] at huP ⊢; exact localBlock_eq_of_mem hu huP
          have hmem : localBlock G x uP ∈ localBlocks G x := hb ▸ P.2
          simp only [liftCoeff, hmem, ↓reduceDIte]
          exact congr_arg (fun B : localBlocks G x => a.1 B) (Subtype.ext hb)
        have hB_eq : liftCoeff uB = a.1 baseBlock := by
          have hb : localBlock G x uB = baseBlock.1 := localBlock_eq_of_mem hseed huB
          have hmem : localBlock G x uB ∈ localBlocks G x := hb ▸ baseBlock.2
          simp only [liftCoeff, hmem, ↓reduceDIte]
          exact congr_arg (fun B : localBlocks G x => a.1 B) (Subtype.ext hb)
        rw [← hP_eq, ← hB_eq]
        exact hrel
      ext P
      rw [hconst aLeft P, hconst aRight P]
      exact hEq
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_self] at hle
  have hrn := LinearMap.finrank_range_add_finrank_ker evalBasis
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range evalBasis) ≤ d := by
    have hle := Submodule.finrank_le (LinearMap.range evalBasis)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
  change (localBlocks G x).card - 1 ≤ d
  omega

/-- Rank-Nullity Lower Bound: in a connected Eulerian `r`-regular flat co-Eulerian graph with
`1 ≤ r`, the `𝔽₂`-rank of the adjacency matrix is at least `r + localBlockCount G x - 2`. -/
theorem IsFlatCoEulerian.rank_ge_deg_add_localBlockCount_sub_two
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (_hconn : G.Connected) (hflat : IsFlatCoEulerian G) (heul : IsEulerian G)
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) (x : V) :
    r + localBlockCount G x - 2 ≤ Module.finrank (ZMod 2) (colSpace G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdeg : (G.neighborFinset x).card = r := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
  have hne : (G.neighborFinset x).Nonempty := Finset.card_pos.mp (by omega)
  let nbrSub : Submodule (ZMod 2) (colSpace G) := (nbrSpan G x).comap (colSpace G).subtype
  have hnbrSub_finrank : Module.finrank (ZMod 2) nbrSub = r - 1 := by
    have hmap : nbrSub.map (colSpace G).subtype = nbrSpan G x := by
      ext y
      simp only [Submodule.mem_map, Submodule.coe_subtype, nbrSub, Submodule.mem_comap]
      constructor
      · rintro ⟨⟨_, _⟩, hy, rfl⟩; exact hy
      · intro hy; exact ⟨⟨y, nbrSpan_le_colSpace G x hy⟩, hy, rfl⟩
    have heq := (Submodule.equivMapOfInjective (colSpace G).subtype (colSpace G).injective_subtype
      nbrSub).finrank_eq
    rw [hmap, finrank_nbrSpan_eq_deg_sub_one hflat heul hdeg hr] at heq
    exact heq
  have hker_ge : r - 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker (blockParityMap G x)) := by
    rw [← hnbrSub_finrank]
    exact Submodule.finrank_mono (nbrSub_le_ker_blockParityMap hflat x)
  have hrange_ge : localBlockCount G x - 1 ≤
      Module.finrank (ZMod 2) (LinearMap.range (blockParityMap G x)) :=
    localBlockCount_sub_one_le_finrank_range_blockParityMap hflat heul hne
  have hblocks_pos : 1 ≤ localBlockCount G x := by
    rcases hne with ⟨u, hu⟩
    exact Finset.card_pos.mpr ⟨localBlock G x u, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (blockParityMap G x)
  omega

/-- Equality in the rank-nullity lower bound `rank(A) = r + localBlockCount G x - 2` forces every
vertex distinct from and nonadjacent to `x` to lie at distance two from `x`. -/
theorem IsFlatCoEulerian.distTwo_of_rank_eq_deg_add_localBlockCount_sub_two
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (_hconn : G.Connected) (hflat : IsFlatCoEulerian G) (heul : IsEulerian G)
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) {x : V}
    (hrank : Module.finrank (ZMod 2) (colSpace G) = r + localBlockCount G x - 2) :
    ∀ w : V, w ≠ x → ¬ G.Adj x w → w ∈ distTwo G x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdeg : (G.neighborFinset x).card = r := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
  have hx_ne : (G.neighborFinset x).Nonempty := Finset.card_pos.mp (by omega)
  let nbrSub : Submodule (ZMod 2) (colSpace G) := (nbrSpan G x).comap (colSpace G).subtype
  have hnbrSub_le : nbrSub ≤ LinearMap.ker (blockParityMap G x) :=
    nbrSub_le_ker_blockParityMap hflat x
  have hnbrSub_finrank : Module.finrank (ZMod 2) nbrSub = r - 1 := by
    have hmap : nbrSub.map (colSpace G).subtype = nbrSpan G x := by
      ext y
      simp only [Submodule.mem_map, Submodule.coe_subtype, nbrSub, Submodule.mem_comap]
      constructor
      · rintro ⟨⟨_, _⟩, hy, rfl⟩; exact hy
      · intro hy; exact ⟨⟨y, nbrSpan_le_colSpace G x hy⟩, hy, rfl⟩
    have heq := (Submodule.equivMapOfInjective (colSpace G).subtype (colSpace G).injective_subtype
      nbrSub).finrank_eq
    rw [hmap, finrank_nbrSpan_eq_deg_sub_one hflat heul hdeg hr] at heq
    exact heq
  have hker_ge : r - 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker (blockParityMap G x)) := by
    rw [← hnbrSub_finrank]
    exact Submodule.finrank_mono hnbrSub_le
  have hrange_ge : localBlockCount G x - 1 ≤
      Module.finrank (ZMod 2) (LinearMap.range (blockParityMap G x)) :=
    localBlockCount_sub_one_le_finrank_range_blockParityMap hflat heul hx_ne
  have hblocks_pos : 1 ≤ localBlockCount G x := by
    rcases hx_ne with ⟨u, hu⟩
    exact Finset.card_pos.mpr ⟨localBlock G x u, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (blockParityMap G x)
  have hker_eq_dim :
      Module.finrank (ZMod 2) nbrSub =
        Module.finrank (ZMod 2) (LinearMap.ker (blockParityMap G x)) := by
    omega
  have hker_eq : nbrSub = LinearMap.ker (blockParityMap G x) :=
    Submodule.eq_of_le_of_finrank_eq hnbrSub_le hker_eq_dim
  intro w hwx hnadj
  by_contra hw_not
  have hw_no_comm : ∀ u ∈ G.neighborFinset x, ¬ G.Adj u w := by
    intro u hu huw
    apply hw_not
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwx, hnadj, ⟨u, ?_⟩⟩
    exact mem_commonNeighbors.mpr ⟨(SimpleGraph.mem_neighborFinset G x u).mp hu, huw.symm⟩
  have hcol_ker : ⟨colVec G w, colVec_mem_colSpace G w⟩ ∈ LinearMap.ker (blockParityMap G x) := by
    ext P
    change ∑ u ∈ P.1, colVec G w u = 0
    refine Finset.sum_eq_zero fun u huP => ?_
    have hnot : ¬ G.Adj u w := hw_no_comm u (localBlocks_subset_neighborFinset P.2 huP)
    simp [colVec, adjMatrixZ2_apply, hnot]
  rw [← hker_eq] at hcol_ker
  have hcol_mem : colVec G w ∈ nbrSpan G x := hcol_ker
  have hw_ne : (G.neighborFinset w).Nonempty := by
    have hdeg_w : (G.neighborFinset w).card = r := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg w]
    exact Finset.card_pos.mp (by omega)
  exact hflat.colVec_not_mem_nbrSpan_of_not_adj heul hx_ne hw_ne hnadj hcol_mem

end RankNullityBounds

section GlobalOddOrderBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every connected odd-order `r`-regular flat co-Eulerian graph of order at least three satisfies
`r + 2 ≤ rank(A)` and `2 * r + 5 ≤ |V|`. -/
theorem IsFlatCoEulerian.odd_order_rank_ge_deg_add_two
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G)
    (hodd : Odd (Fintype.card V)) (hcard : 3 ≤ Fintype.card V)
    {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    r + 2 ≤ Module.finrank (ZMod 2) (colSpace G) ∧ 2 * r + 5 ≤ Fintype.card V := by
  let root : V := hconn.nonempty.some
  have hr_pos : 1 ≤ r := by
    obtain ⟨r', hreg', hr'_pos⟩ := hflat.exists_regular_degree hconn (by omega)
    have hreq : r = r' := (hreg root).symm.trans (hreg' root)
    omega
  have heul : IsEulerian G :=
    (hflat.odd_order_eulerian_and_four_dvd hconn hodd hcard hreg).1
  have hfour : 4 ≤ localBlockCount G root :=
    hflat.four_le_localBlockCount_of_odd_card hconn hodd hcard root
  have hrank_lb := hflat.rank_ge_deg_add_localBlockCount_sub_two hconn heul hreg hr_pos root
  have hrank : r + 2 ≤ Module.finrank (ZMod 2) (colSpace G) := by omega
  have htwo_le : 2 * Module.finrank (ZMod 2) (colSpace G) ≤ Fintype.card V :=
    adjMatrixZ2_two_mul_rank_le G heul hflat.1
  rcases hodd with ⟨m, hm⟩
  exact ⟨hrank, by omega⟩

/-- If a vertex `x` in a connected odd-order `r`-regular flat co-Eulerian graph of order at least
three has an independent (triangle-free) neighbourhood, then `localBlockCount G x = r`,
`2 * r - 2 ≤ rank(A)`, `4 * r - 3 ≤ |V|`, and `29 ≤ |V|`. -/
theorem IsFlatCoEulerian.odd_order_triangleFree_bound
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G)
    (hodd : Odd (Fintype.card V)) (hcard : 3 ≤ Fintype.card V)
    {r : ℕ} (hreg : G.IsRegularOfDegree r) {x : V}
    (htf : ∀ u ∈ G.neighborFinset x, ∀ v ∈ G.neighborFinset x, ¬ G.Adj u v) :
    localBlockCount G x = r ∧
    2 * r - 2 ≤ Module.finrank (ZMod 2) (colSpace G) ∧
    4 * r - 3 ≤ Fintype.card V ∧
    29 ≤ Fintype.card V := by
  have hdeg : (G.neighborFinset x).card = r := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
  have hblock_sing : ∀ u ∈ G.neighborFinset x, localBlock G x u = {u} := by
    intro u hu
    have hP_mem : localBlock G x u ∈ localBlocks G x := Finset.mem_image.mpr ⟨u, hu, rfl⟩
    have hu_in : u ∈ localBlock G x u := mem_localBlock_self hu
    rcases hflat.localBlocks_trichotomy hP_mem with ⟨hcard_one, _⟩ | ⟨_, _, _, hoddSq⟩ |
        ⟨_, _, Q, hQ_mem, _, _, _, _, _, hbip⟩
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard_one
      rw [ha_eq] at hu_in ⊢
      rw [Finset.mem_singleton.mp hu_in]
    · exfalso
      obtain ⟨v, hv⟩ := (hoddSq.2.2.1 ⟨u, hu_in⟩).1
      have huv : G.Adj u v.1 := (Finset.mem_filter.mp hv).2
      exact htf u hu v.1 (localBlocks_subset_neighborFinset hP_mem v.2) huv
    · exfalso
      obtain ⟨v, hv⟩ := (hbip.1 ⟨u, hu_in⟩).1
      have huv : G.Adj u v.1 := (Finset.mem_filter.mp hv).2
      exact htf u hu v.1 (localBlocks_subset_neighborFinset hQ_mem v.2) huv
  have hblocks_eq : localBlocks G x = (G.neighborFinset x).image (fun u => ({u} : Finset V)) := by
    unfold localBlocks
    exact Finset.image_congr hblock_sing
  have hcnt : localBlockCount G x = r := by
    rw [localBlockCount, hblocks_eq, Finset.card_image_of_injective _ Finset.singleton_injective,
      hdeg]
  have hr_ge : 8 ≤ r := hflat.odd_order_deg_ge_eight hconn hodd hcard hreg
  have heul : IsEulerian G :=
    (hflat.odd_order_eulerian_and_four_dvd hconn hodd hcard hreg).1
  have hrank_lb := hflat.rank_ge_deg_add_localBlockCount_sub_two hconn heul hreg (by omega) x
  rw [hcnt] at hrank_lb
  have hrank : 2 * r - 2 ≤ Module.finrank (ZMod 2) (colSpace G) := by omega
  have htwo_le : 2 * Module.finrank (ZMod 2) (colSpace G) ≤ Fintype.card V :=
    adjMatrixZ2_two_mul_rank_le G heul hflat.1
  rcases hodd with ⟨m, hm⟩
  exact ⟨hcnt, hrank, by omega, by omega⟩

end GlobalOddOrderBounds

section CommonNeighborsAndPairTouch

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Distinct vertices `u, v` different from `x` cannot share the same nonempty common-neighbour
set with `x` in a flat co-Eulerian graph. -/
theorem IsFlatCoEulerian.commonNeighbors_ne_of_ne
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x u v : V}
    (hux : u ≠ x) (hvx : v ≠ x) (huv : u ≠ v)
    (hne : (commonNeighbors G x u).Nonempty) :
    commonNeighbors G x u ≠ commonNeighbors G x v := by
  intro heq
  have htriple_eq : tripleNeighbors G x u v = commonNeighbors G x u := by
    ext z
    simp only [mem_tripleNeighbors, mem_commonNeighbors]
    constructor
    · rintro ⟨hxz, huz, _⟩
      exact ⟨hxz, huz⟩
    · rintro ⟨hxz, huz⟩
      have hz_mem : z ∈ commonNeighbors G x v := by
        rw [← heq]
        exact mem_commonNeighbors.mpr ⟨hxz, huz⟩
      exact ⟨hxz, huz, (mem_commonNeighbors.mp hz_mem).2⟩
  have hodd : Odd (tripleNeighbors G x u v).card :=
    hflat.odd_tripleNeighbors hux.symm hvx.symm huv (htriple_eq.symm ▸ hne)
  rw [htriple_eq] at hodd
  exact not_odd_of_even_nat (hflat.1 x u hux.symm) hodd

/-- Pair-touch parity identity: for any two (not necessarily distinct) canonical local blocks
`leftBlock, rightBlock ∈ localBlocks G x` in an Eulerian flat co-Eulerian graph, one plus the
number of vertices in `distTwo G x` touching both blocks is even. -/
theorem IsFlatCoEulerian.block_pair_touch_even
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) (heul : IsEulerian G)
    {x : V} {leftBlock rightBlock : Finset V}
    (hleft : leftBlock ∈ localBlocks G x) (hright : rightBlock ∈ localBlocks G x) :
    Even (1 + ((distTwo G x).filter (fun w =>
      (leftBlock.filter (G.Adj w)).Nonempty ∧ (rightBlock.filter (G.Adj w)).Nonempty)).card) := by
  have hdot : dotProduct (blockSumVec G leftBlock) (blockSumVec G rightBlock) = 0 :=
    dotProduct_colSpace_eq_zero heul hflat.1
      (hflat.blockSumVec_mem_colSpace leftBlock) (hflat.blockSumVec_mem_colSpace rightBlock)
  obtain ⟨hL_x, hL_nbr, hL_non⟩ := hflat.blockSumVec_apply hleft
  obtain ⟨hR_x, _, hR_non⟩ := hflat.blockSumVec_apply hright
  have hterm : ∀ v : V,
      blockSumVec G leftBlock v * blockSumVec G rightBlock v =
        if v = x ∨ (v ∈ distTwo G x ∧
            (leftBlock.filter (G.Adj v)).Nonempty ∧ (rightBlock.filter (G.Adj v)).Nonempty) then
          1
        else 0 := by
    intro v
    by_cases hvx : v = x
    · subst hvx
      rw [hL_x, hR_x, mul_one, ite_eq_left (Or.inl rfl)]
    · by_cases hxv : G.Adj x v
      · have hv_nbr : v ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x v).mpr hxv
        have hv_not_distTwo : v ∉ distTwo G x := by simp [distTwo, hxv]
        rw [hL_nbr v hv_nbr, zero_mul, ite_eq_right (by tauto)]
      · by_cases hv_distTwo : v ∈ distTwo G x
        · by_cases hboth :
              (leftBlock.filter (G.Adj v)).Nonempty ∧ (rightBlock.filter (G.Adj v)).Nonempty
          · rw [(hL_non v hvx hxv).mpr hboth.1, (hR_non v hvx hxv).mpr hboth.2, mul_one,
              ite_eq_left (Or.inr ⟨hv_distTwo, hboth⟩)]
          · rw [ite_eq_right (by tauto)]
            rcases zmod2_eq_zero_or_one (blockSumVec G leftBlock v * blockSumVec G rightBlock v) with
                hzero | hone
            · exact hzero
            · rcases (zmod2_mul_eq_one_iff _ _).mp hone with ⟨hLeftOne, hRightOne⟩
              exact (hboth ⟨(hL_non v hvx hxv).mp hLeftOne, (hR_non v hvx hxv).mp hRightOne⟩).elim
        · have hno_L : ¬ (leftBlock.filter (G.Adj v)).Nonempty := by
            intro ⟨u, hu⟩
            rcases Finset.mem_filter.mp hu with ⟨huL, hvu⟩
            apply hv_distTwo
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvx, hxv, ⟨u, ?_⟩⟩
            exact mem_commonNeighbors.mpr
              ⟨(SimpleGraph.mem_neighborFinset G x u).mp
                (localBlocks_subset_neighborFinset hleft huL), hvu⟩
          have hLeftZero : blockSumVec G leftBlock v = 0 := by
            rcases zmod2_eq_zero_or_one (blockSumVec G leftBlock v) with hzero | hone
            · exact hzero
            · exact (hno_L ((hL_non v hvx hxv).mp hone)).elim
          rw [hLeftZero, zero_mul, ite_eq_right (by tauto)]
  have hsum :
      dotProduct (blockSumVec G leftBlock) (blockSumVec G rightBlock) =
        ((1 + ((distTwo G x).filter (fun w =>
          (leftBlock.filter (G.Adj w)).Nonempty ∧
            (rightBlock.filter (G.Adj w)).Nonempty)).card : ℕ) : ZMod 2) := by
    simp only [dotProduct]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    have hfilt :
        Finset.univ.filter (fun v : V => v = x ∨ (v ∈ distTwo G x ∧
            (leftBlock.filter (G.Adj v)).Nonempty ∧ (rightBlock.filter (G.Adj v)).Nonempty)) =
          insert x ((distTwo G x).filter (fun w =>
            (leftBlock.filter (G.Adj w)).Nonempty ∧ (rightBlock.filter (G.Adj w)).Nonempty)) := by
      ext v
      simp
    have hx_not : x ∉ (distTwo G x).filter (fun w =>
        (leftBlock.filter (G.Adj w)).Nonempty ∧ (rightBlock.filter (G.Adj w)).Nonempty) := by
      simp [distTwo]
    rw [hfilt, Finset.card_insert_of_notMem hx_not, add_comm]
  rw [hsum] at hdot
  exact (even_iff_natCast_zmod2_eq_zero _).mpr hdot

end CommonNeighborsAndPairTouch

end FlatCoEulerianGraphs
