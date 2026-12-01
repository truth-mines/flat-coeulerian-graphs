module

public import FlatCoEulerianGraphs.ChallengeDefs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Flat Co-Eulerian Graphs over `𝔽₂`: Definitions and Parallel Transport

This module defines Eulerian, co-Eulerian, and flat co-Eulerian finite simple graphs over `𝔽₂`,
together with the `𝔽₂`-adjacency matrix and parallel transport matrices `P_{x, v}` from
Shahn Majid, *Quantum Riemannian geometries on graphs over `𝔽₂`* (`arXiv:2611.39915v1`,
Lemma 4.2 and Proposition 4.4).

Main definitions and results:
* `commonNeighbors`, `tripleNeighbors`: finite common-neighbour and triple-neighbour sets.
* `IsEulerian`, `IsCoEulerian`, `flatTripleTest`, `IsFlatCoEulerian`: graph predicates.
* `adjMatrixZ2` and its symmetry, zero diagonal, square entry formula, and nilpotence
  (`adjMatrixZ2_sq_eq_zero`) for Eulerian co-Eulerian graphs.
* `transportEntry`, `transportMatrix`: the parallel transport matrix `P_{x, v}` between
  neighbour sets `N(x)` and `N(v)`.
* `transportMatrix_transpose`: `P_{x, v}ᵀ = P_{v, x}`.
* `transport_mul_apply`: explicit entrywise formula for `P_{v, b} * P_{x, v}` in a co-Eulerian
  graph, yielding `isFlatCoEulerian_iff_transport_const`.
* `IsFlatCoEulerian.transport_return_eq_one`: round-trip transport `P_{v, x} * P_{x, v} = 1`
  along every edge in a flat co-Eulerian graph.
* `completeGraph_even_isFlatCoEulerian`: non-vacuity witness showing every complete graph of even
  order is flat co-Eulerian.
-/

set_option autoImplicit false

@[expose] public section

namespace FlatCoEulerianGraphs

open SimpleGraph
open scoped Matrix

section ZModTwoHelpers

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

lemma zmod2_one_add_eq_zero_iff (a : ZMod 2) : a + 1 = 0 ↔ a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

lemma zmod2_if_not_eq_eq_one_add {α : Type*} [DecidableEq α] (x z : α) :
    (if x = z then (0 : ZMod 2) else 1) = 1 + (if x = z then 1 else 0) := by
  split_ifs <;> decide

lemma even_iff_natCast_zmod2_eq_zero (n : ℕ) : Even n ↔ (n : ZMod 2) = 0 := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

lemma odd_iff_natCast_zmod2_eq_one (n : ℕ) : Odd n ↔ (n : ZMod 2) = 1 := by
  rw [Nat.odd_iff]
  have hmod : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod n 2).symm
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide

end ZModTwoHelpers

section GraphPredicates

variable {V : Type*}

lemma mem_commonNeighbors [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V} :
    w ∈ commonNeighbors G u v ↔ G.Adj u w ∧ G.Adj v w := by
  simp [commonNeighbors]

lemma mem_tripleNeighbors [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v w z : V} :
    z ∈ tripleNeighbors G u v w ↔ G.Adj u z ∧ G.Adj v z ∧ G.Adj w z := by
  simp [tripleNeighbors]

lemma commonNeighbors_comm [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    commonNeighbors G u v = commonNeighbors G v u :=
  Finset.inter_comm _ _

lemma commonNeighbors_self [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    commonNeighbors G u u = G.neighborFinset u :=
  Finset.inter_self _

end GraphPredicates

section AdjacencyMatrix

variable {V : Type*}

@[simp]
lemma adjMatrixZ2_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    adjMatrixZ2 G u v = if G.Adj u v then 1 else 0 :=
  rfl

lemma adjMatrixZ2_symm (G : SimpleGraph V) [DecidableRel G.Adj] :
    (adjMatrixZ2 G)ᵀ = adjMatrixZ2 G := by
  ext u v
  simp only [Matrix.transpose_apply, adjMatrixZ2_apply, G.adj_comm]

lemma adjMatrixZ2_diag (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    adjMatrixZ2 G u u = 0 := by
  simp [adjMatrixZ2_apply]

lemma adjMatrixZ2_mul_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (adjMatrixZ2 G * adjMatrixZ2 G) u v = ((commonNeighbors G u v).card : ZMod 2) := by
  rw [Matrix.mul_apply]
  have hterm :
      ∀ w : V, adjMatrixZ2 G u w * adjMatrixZ2 G w v =
        if w ∈ commonNeighbors G u v then (1 : ZMod 2) else 0 := by
    intro w
    simp only [adjMatrixZ2_apply, mem_commonNeighbors, G.adj_comm w v]
    by_cases hu : G.Adj u w <;> by_cases hv : G.Adj v w <;> simp [hu, hv]
  simp_rw [hterm]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma adjMatrixZ2_mul_apply_self [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (adjMatrixZ2 G * adjMatrixZ2 G) u u = ((G.neighborFinset u).card : ZMod 2) := by
  rw [adjMatrixZ2_mul_apply, commonNeighbors_self]

theorem adjMatrixZ2_sq_eq_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heul : IsEulerian G) (hco : IsCoEulerian G) :
    adjMatrixZ2 G * adjMatrixZ2 G = 0 := by
  ext u v
  simp only [Matrix.zero_apply]
  by_cases huv : u = v
  · subst huv
    rw [adjMatrixZ2_mul_apply_self]
    exact (even_iff_natCast_zmod2_eq_zero _).mp (heul u)
  · rw [adjMatrixZ2_mul_apply]
    exact (even_iff_natCast_zmod2_eq_zero _).mp (hco u v huv)

end AdjacencyMatrix

section ParallelTransport

variable {V : Type*}

@[simp]
lemma transportMatrix_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x v : V)
    (z : G.neighborFinset v) (y : G.neighborFinset x) :
    transportMatrix G x v z y = transportEntry G x v y.1 z.1 :=
  rfl

theorem transportMatrix_transpose [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x v : V) :
    (transportMatrix G x v)ᵀ = transportMatrix G v x := by
  ext y z
  simp only [Matrix.transpose_apply, transportMatrix_apply, transportEntry]
  have hxy : G.Adj x y.1 := (SimpleGraph.mem_neighborFinset G x y.1).mp y.2
  have hvz : G.Adj v z.1 := (SimpleGraph.mem_neighborFinset G v z.1).mp z.2
  by_cases hvy : v = y.1 <;> by_cases hxz : x = z.1
  · simp [hvy, hxz]
  · have hyz : G.Adj y.1 z.1 := hvy ▸ hvz
    simp [hvy, hxz, hyz]
    decide
  · have hzy : G.Adj z.1 y.1 := hxz ▸ hxy
    simp [hvy, hxz, hzy]
    decide
  · simp [hvy, hxz, G.adj_comm y.1 z.1]

theorem transport_mul_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hco : IsCoEulerian G)
    {x y b c v : V} (hxy : G.Adj x y) (hbc : G.Adj b c) (hv : v ∈ commonNeighbors G x b) :
    (transportMatrix G v b * transportMatrix G x v)
        ⟨c, (SimpleGraph.mem_neighborFinset G b c).mpr hbc⟩
        ⟨y, (SimpleGraph.mem_neighborFinset G x y).mpr hxy⟩ =
      flatTripleTest G x y c v +
        (if x = b then 0 else 1) * (if G.Adj y b then 1 else 0) := by
  have hxv : G.Adj x v := (mem_commonNeighbors.mp hv).1
  have hbv : G.Adj b v := (mem_commonNeighbors.mp hv).2
  have hvx : x ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v x).mpr hxv.symm
  have hvb : b ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v b).mpr hbv.symm
  rw [Matrix.mul_apply]
  have hsum_eq :
      ∑ z : G.neighborFinset v,
          transportMatrix G v b ⟨c, (SimpleGraph.mem_neighborFinset G b c).mpr hbc⟩ z *
          transportMatrix G x v z ⟨y, (SimpleGraph.mem_neighborFinset G x y).mpr hxy⟩ =
      ∑ z ∈ G.neighborFinset v,
          transportEntry G v b z c * transportEntry G x v y z := by
    simpa only [transportMatrix_apply] using
      (Finset.sum_coe_sort (G.neighborFinset v)
        (fun z => transportEntry G v b z c * transportEntry G x v y z))
  rw [hsum_eq]
  -- Expand the product of the two sums into four sums over `z ∈ N(v)`.
  have hexpand :
      ∀ z : V,
        transportEntry G v b z c * transportEntry G x v y z =
          ((if b = z then (1 : ZMod 2) else 0) * (if v = y then 1 else 0) +
           (if b = z then (1 : ZMod 2) else 0) *
             ((if x = z then 0 else 1) * (if G.Adj y z then 1 else 0))) +
          ((if v = c then (0 : ZMod 2) else 1) * (if G.Adj z c then 1 else 0) *
             (if v = y then 1 else 0) +
           (if v = c then (0 : ZMod 2) else 1) * (if G.Adj z c then 1 else 0) *
             ((if x = z then 0 else 1) * (if G.Adj y z then 1 else 0))) := by
    intro z
    simp only [transportEntry]
    ring
  simp_rw [hexpand, Finset.sum_add_distrib]
  -- Term for `b = z` paired with `v = y`.
  have hterm_by :
      ∑ z ∈ G.neighborFinset v,
          (if b = z then (1 : ZMod 2) else 0) * (if v = y then 1 else 0) =
        if v = y then 1 else 0 := by
    rw [← Finset.sum_mul]
    have hdelta : ∑ z ∈ G.neighborFinset v, (if b = z then (1 : ZMod 2) else 0) = 1 := by
      simp [hvb]
    rw [hdelta, one_mul]
  -- Term for `b = z` paired with the adjacency entry.
  have hterm_badj :
      ∑ z ∈ G.neighborFinset v,
          (if b = z then (1 : ZMod 2) else 0) *
            ((if x = z then 0 else 1) * (if G.Adj y z then 1 else 0)) =
        (if x = b then 0 else 1) * (if G.Adj y b then 1 else 0) := by
    have hrew :
        ∀ z : V,
          (if b = z then (1 : ZMod 2) else 0) *
            ((if x = z then 0 else 1) * (if G.Adj y z then 1 else 0)) =
          if z = b then (if x = b then 0 else 1) * (if G.Adj y b then 1 else 0) else 0 := by
      intro z
      by_cases hzb : z = b
      · subst hzb; simp
      · have hbz : b ≠ z := Ne.symm hzb
        simp [hzb, hbz]
    simp_rw [hrew]
    simp [hvb]
  -- Term for `G.Adj z c` paired with `v = y` vanishes by co-Eulerianity of `(v, c)`.
  have hterm_cy :
      ∑ z ∈ G.neighborFinset v,
          (if v = c then (0 : ZMod 2) else 1) * (if G.Adj z c then 1 else 0) *
            (if v = y then 1 else 0) = 0 := by
    by_cases hvc : v = c
    · simp [hvc]
    · have hpull :
          ∑ z ∈ G.neighborFinset v,
              (if v = c then (0 : ZMod 2) else 1) * (if G.Adj z c then 1 else 0) *
                (if v = y then 1 else 0) =
            (∑ z ∈ G.neighborFinset v, if G.Adj z c then (1 : ZMod 2) else 0) *
              (if v = y then 1 else 0) := by
        simp [hvc]
      rw [hpull]
      have hcount :
          ∑ z ∈ G.neighborFinset v, (if G.Adj z c then (1 : ZMod 2) else 0) =
            ((commonNeighbors G v c).card : ZMod 2) := by
        have hfilter :
            (G.neighborFinset v).filter (fun z => G.Adj z c) = commonNeighbors G v c := by
          ext z
          simp [G.adj_comm z c]
        rw [Finset.sum_boole, hfilter]
      rw [hcount, (even_iff_natCast_zmod2_eq_zero _).mp (hco v c hvc), zero_mul]
  -- Term for `G.Adj z c` paired with `(x ≠ z) * G.Adj y z` counts triples plus `G.Adj x c`.
  have hterm_triple :
      ∑ z ∈ G.neighborFinset v,
          (if v = c then (0 : ZMod 2) else 1) * (if G.Adj z c then 1 else 0) *
            ((if x = z then 0 else 1) * (if G.Adj y z then 1 else 0)) =
        (if v = c then (0 : ZMod 2) else 1) *
          (((tripleNeighbors G v y c).card : ZMod 2) + (if G.Adj x c then 1 else 0)) := by
    have hfactor :
        ∀ z : V,
          (if v = c then (0 : ZMod 2) else 1) * (if G.Adj z c then 1 else 0) *
            ((if x = z then 0 else 1) * (if G.Adj y z then 1 else 0)) =
          (if v = c then (0 : ZMod 2) else 1) *
            ((if G.Adj y z ∧ G.Adj c z then (1 : ZMod 2) else 0) +
             (if z = x then (if G.Adj x c then (1 : ZMod 2) else 0) else 0)) := by
      intro z
      rw [zmod2_if_not_eq_eq_one_add x z]
      by_cases hzx : z = x
      · subst hzx
        have hyx : G.Adj y z := hxy.symm
        by_cases hzc : G.Adj z c <;> simp [hyx, hzc, G.adj_comm c z]
      · have hxz : x ≠ z := Ne.symm hzx
        by_cases hyz : G.Adj y z <;> by_cases hzc : G.Adj z c <;>
          simp [hzx, hxz, hyz, hzc, G.adj_comm c z]
    simp_rw [hfactor, ← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    congr 1
    · have hfilter :
          (G.neighborFinset v).filter (fun z => G.Adj y z ∧ G.Adj c z) =
            tripleNeighbors G v y c := by
        ext z
        simp
      rw [Finset.sum_boole, hfilter]
    · simp [hvx]
  rw [hterm_by, hterm_badj, hterm_cy, hterm_triple, zero_add]
  simp only [flatTripleTest]
  ring

theorem isFlatCoEulerian_iff_transport_const [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsFlatCoEulerian G ↔
      IsCoEulerian G ∧
        ∀ x b v w : V, v ∈ commonNeighbors G x b → w ∈ commonNeighbors G x b →
          transportMatrix G v b * transportMatrix G x v =
            transportMatrix G w b * transportMatrix G x w := by
  constructor
  · rintro ⟨hco, hconst⟩
    refine ⟨hco, ?_⟩
    intro x b v w hv hw
    ext ⟨c, hc⟩ ⟨y, hy⟩
    have hbc : G.Adj b c := (SimpleGraph.mem_neighborFinset G b c).mp hc
    have hxy : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp hy
    rw [transport_mul_apply G hco hxy hbc hv, transport_mul_apply G hco hxy hbc hw,
      hconst x y b c hxy hbc v w hv hw]
  · rintro ⟨hco, hmat⟩
    refine ⟨hco, ?_⟩
    intro x y b c hxy hbc v w hv hw
    have hentry := congr_arg
      (fun M : Matrix (G.neighborFinset b) (G.neighborFinset x) (ZMod 2) =>
        M ⟨c, (SimpleGraph.mem_neighborFinset G b c).mpr hbc⟩
          ⟨y, (SimpleGraph.mem_neighborFinset G x y).mpr hxy⟩)
      (hmat x b v w hv hw)
    rw [transport_mul_apply G hco hxy hbc hv, transport_mul_apply G hco hxy hbc hw] at hentry
    exact add_right_cancel hentry

theorem IsFlatCoEulerian.transport_return_eq_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x v : V} (hxv : G.Adj x v) :
    transportMatrix G v x * transportMatrix G x v = 1 := by
  ext ⟨c, hc⟩ ⟨y, hy⟩
  have hxc : G.Adj x c := (SimpleGraph.mem_neighborFinset G x c).mp hc
  have hxy : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp hy
  have hv_mem : v ∈ commonNeighbors G x x := mem_commonNeighbors.mpr ⟨hxv, hxv⟩
  have hy_mem : y ∈ commonNeighbors G x x := mem_commonNeighbors.mpr ⟨hxy, hxy⟩
  rw [transport_mul_apply G hflat.1 hxy hxc hv_mem]
  simp only [↓reduceIte, zero_mul, add_zero]
  rw [hflat.2 x y x c hxy hxc v y hv_mem hy_mem]
  simp only [flatTripleTest, ↓reduceIte, hxc, Matrix.one_apply, Subtype.mk.injEq]
  by_cases hcy : c = y
  · subst hcy; simp
  · have hyc : y ≠ c := Ne.symm hcy
    have htriple : tripleNeighbors G y y c = commonNeighbors G y c := by
      simp [tripleNeighbors, commonNeighbors, Finset.inter_self]
    rw [ite_eq_right hyc, ite_eq_right hcy, htriple,
      (even_iff_natCast_zmod2_eq_zero _).mp (hflat.1 y c hyc)]
    decide

end ParallelTransport

section CompleteGraphWitness

variable {V : Type*}

private lemma completeGraph_commonNeighbors [Fintype V] [DecidableEq V] (u v : V) :
    commonNeighbors (⊤ : SimpleGraph V) u v = (Finset.univ.erase u).erase v := by
  ext w
  simp [ne_comm, and_comm]

private lemma completeGraph_commonNeighbors_card [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    (commonNeighbors (⊤ : SimpleGraph V) u v).card = Fintype.card V - 2 := by
  rw [completeGraph_commonNeighbors u v,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  omega

private lemma completeGraph_tripleNeighbors_card [Fintype V] [DecidableEq V]
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (tripleNeighbors (⊤ : SimpleGraph V) u v w).card = Fintype.card V - 3 := by
  have hset :
      tripleNeighbors (⊤ : SimpleGraph V) u v w = ((Finset.univ.erase u).erase v).erase w := by
    ext z
    simp [ne_comm]
    tauto
  rw [hset]
  have hw_mem : w ∈ (Finset.univ.erase u).erase v :=
    Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩⟩
  have hv_mem : v ∈ Finset.univ.erase u :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [Finset.card_erase_of_mem hw_mem, Finset.card_erase_of_mem hv_mem,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  omega

/-- Every complete graph of even order is flat co-Eulerian. -/
theorem completeGraph_even_isFlatCoEulerian [Fintype V] [DecidableEq V]
    (hEven : Even (Fintype.card V)) :
    IsFlatCoEulerian (⊤ : SimpleGraph V) := by
  have hco : IsCoEulerian (⊤ : SimpleGraph V) := by
    intro u v huv
    rw [completeGraph_commonNeighbors_card huv]
    have htwo : 2 ≤ Fintype.card V :=
      Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
    rcases hEven with ⟨m, hm⟩
    exact ⟨m - 1, by omega⟩
  have hval :
      ∀ x y c v : V, x ≠ y → v ≠ x →
        flatTripleTest (⊤ : SimpleGraph V) x y c v =
          if x = c ∨ y = c then 1 else 0 := by
    intro x y c v hxy hvx
    simp only [flatTripleTest, SimpleGraph.top_adj]
    by_cases hxc : x = c
    · subst hxc
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero, true_or]
      have hvc : v ≠ x := hvx
      rw [ite_eq_right hvc, one_mul]
      by_cases hvy : v = y
      · subst hvy
        have htriple : tripleNeighbors (⊤ : SimpleGraph V) v v x =
            commonNeighbors (⊤ : SimpleGraph V) v x := by
          simp [tripleNeighbors, commonNeighbors, Finset.inter_self]
        rw [ite_eq_left rfl, htriple,
          (even_iff_natCast_zmod2_eq_zero _).mp (hco v x hvx), add_zero]
      · rw [ite_eq_right hvy, zero_add,
          completeGraph_tripleNeighbors_card hvy hvx hxy.symm]
        have hthree : 3 ≤ Fintype.card V := by
          have hcard : ({v, y, x} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hxy.symm]
            · simp [hvy, hvx]
          exact hcard ▸ Finset.card_le_univ _
        have hodd : Odd (Fintype.card V - 3) := by
          rcases hEven with ⟨m, hm⟩
          exact ⟨m - 2, by omega⟩
        exact (odd_iff_natCast_zmod2_eq_one _).mp hodd
    · by_cases hyc : y = c
      · subst hyc
        simp only [hxc, ne_eq, not_false_eq_true, ↓reduceIte, or_true]
        by_cases hvy : v = y
        · simp [hvy]
        · rw [ite_eq_right hvy, ite_eq_right hvy, zero_add, one_mul]
          have htriple : tripleNeighbors (⊤ : SimpleGraph V) v y y =
              commonNeighbors (⊤ : SimpleGraph V) v y := by
            simp [tripleNeighbors, commonNeighbors, Finset.inter_assoc, Finset.inter_self]
          rw [htriple, (even_iff_natCast_zmod2_eq_zero _).mp (hco v y hvy), zero_add]
      · simp only [hxc, hyc, ne_eq, not_false_eq_true, ↓reduceIte, or_self]
        by_cases hvy : v = y
        · subst hvy
          rw [ite_eq_left rfl, ite_eq_right hyc, one_mul]
          have htriple : tripleNeighbors (⊤ : SimpleGraph V) v v c =
              commonNeighbors (⊤ : SimpleGraph V) v c := by
            simp [tripleNeighbors, commonNeighbors, Finset.inter_self]
          rw [htriple, (even_iff_natCast_zmod2_eq_zero _).mp (hco v c hyc), zero_add]
          decide
        · by_cases hvc : v = c
          · simp [hvc, Ne.symm hyc]
          · rw [ite_eq_right hvy, ite_eq_right hvc, zero_add, one_mul,
              completeGraph_tripleNeighbors_card hvy hvc hyc]
            have hthree : 3 ≤ Fintype.card V := by
              have hcard : ({v, y, c} : Finset V).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton]
                · simp [hyc]
                · simp [hvy, hvc]
              exact hcard ▸ Finset.card_le_univ _
            have hodd : Odd (Fintype.card V - 3) := by
              rcases hEven with ⟨m, hm⟩
              exact ⟨m - 2, by omega⟩
            rw [(odd_iff_natCast_zmod2_eq_one _).mp hodd]
            decide
  refine ⟨hco, ?_⟩
  intro x y b c hxy _hbc v w hv hw
  have hxy' : x ≠ y := hxy.ne
  have hvx : v ≠ x := (mem_commonNeighbors.mp hv).1.ne.symm
  have hwx : w ≠ x := (mem_commonNeighbors.mp hw).1.ne.symm
  rw [hval x y c v hxy' hvx, hval x y c w hxy' hwx]

end CompleteGraphWitness

end FlatCoEulerianGraphs
