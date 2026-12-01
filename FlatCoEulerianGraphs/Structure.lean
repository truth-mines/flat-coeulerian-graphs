module

public import FlatCoEulerianGraphs.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Structural Theory of Flat Co-Eulerian Graphs over `𝔽₂`

This module formalizes the structural theorems for flat co-Eulerian graphs following
Shahn Majid, *Quantum Riemannian geometries on graphs over `𝔽₂`* (`arXiv:2611.39915v1`,
Propositions 4.4 and 4.5) together with `𝔽₂`-linear rank bounds for symmetric zero-diagonal and
square-zero matrices:

* Regularity and triple-neighbour parity:
  `IsFlatCoEulerian.neighborFinset_card_eq_of_adj`, `IsFlatCoEulerian.exists_regular_degree`,
  `IsFlatCoEulerian.odd_tripleNeighbors`, `IsFlatCoEulerian.ne_neighborFinset`, and
  `IsFlatCoEulerian.odd_order_eulerian_and_four_dvd`.
* `𝔽₂`-linear rank bounds:
  `even_finrank_range_of_symm_zero_diag`, `two_mul_finrank_range_le_of_sq_eq_zero`,
  `adjMatrixZ2_even_rank`, and `adjMatrixZ2_two_mul_rank_le`.
* Cubical covering and degree lower bound for odd order:
  `IsFlatCoEulerian.cubical_covering_dvd_pow` and `IsFlatCoEulerian.odd_order_deg_ge_eight`.
-/

set_option autoImplicit false

@[expose] public section

namespace FlatCoEulerianGraphs

open SimpleGraph
open scoped Matrix

section RegularityAndTriples

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adjacent vertices in a flat co-Eulerian graph have equal degrees, since parallel transport
gives a two-sided inverse between their `𝔽₂`-neighbour spaces. -/
theorem IsFlatCoEulerian.neighborFinset_card_eq_of_adj
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x v : V} (hxv : G.Adj x v) :
    (G.neighborFinset x).card = (G.neighborFinset v).card := by
  let transportFwd : (G.neighborFinset x → ZMod 2) ≃ (G.neighborFinset v → ZMod 2) :=
    { toFun := (transportMatrix G x v).mulVec
      invFun := (transportMatrix G v x).mulVec
      left_inv := fun u => by
        rw [Matrix.mulVec_mulVec, hflat.transport_return_eq_one hxv, Matrix.one_mulVec]
      right_inv := fun w => by
        rw [Matrix.mulVec_mulVec, hflat.transport_return_eq_one hxv.symm, Matrix.one_mulVec] }
  have hcard := Fintype.card_congr transportFwd
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe] at hcard
  exact Nat.pow_right_injective (by decide : 1 < 2) hcard

private lemma IsFlatCoEulerian.neighborFinset_card_eq_of_walk
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {u v : V} (p : G.Walk u v) :
    (G.neighborFinset u).card = (G.neighborFinset v).card := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hflat.neighborFinset_card_eq_of_adj hadj).trans ih

/-- Every connected flat co-Eulerian graph on at least two vertices is regular of positive degree. -/
theorem IsFlatCoEulerian.exists_regular_degree
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G) (hcard : 2 ≤ Fintype.card V) :
    ∃ r : ℕ, G.IsRegularOfDegree r ∧ 1 ≤ r := by
  let root : V := hconn.nonempty.some
  refine ⟨(G.neighborFinset root).card, ?_, ?_⟩
  · intro u
    rcases hconn root u with ⟨p⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (hflat.neighborFinset_card_eq_of_walk p).symm
  · have hlt : 1 < Fintype.card V := by omega
    obtain ⟨other, hne⟩ := Fintype.exists_ne_of_one_lt_card hlt root
    rcases hconn root other with ⟨p⟩
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ next _ hadj _ =>
        exact Finset.card_pos.mpr ⟨next, (SimpleGraph.mem_neighborFinset G root next).mpr hadj⟩

/-- In a flat co-Eulerian graph, any three pairwise distinct vertices with at least one common
neighbour have oddly many common neighbours. -/
theorem IsFlatCoEulerian.odd_tripleNeighbors
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hne : (tripleNeighbors G u v w).Nonempty) :
    Odd (tripleNeighbors G u v w).card := by
  rcases hne with ⟨x, hx⟩
  obtain ⟨hux, hvx, hwx⟩ := mem_tripleNeighbors.mp hx
  have hxu : G.Adj x u := hux.symm
  have hxv : G.Adj x v := hvx.symm
  have hxw : G.Adj x w := hwx.symm
  have htest := hflat.2 x v x w hxv hxw u v
    (mem_commonNeighbors.mpr ⟨hxu, hxu⟩)
    (mem_commonNeighbors.mpr ⟨hxv, hxv⟩)
  simp only [flatTripleTest, hxw, ↓reduceIte, huv, huw, hvw, zero_add, one_mul] at htest
  have htriple_self : tripleNeighbors G v v w = commonNeighbors G v w := by
    simp [tripleNeighbors, commonNeighbors, Finset.inter_self]
  rw [htriple_self, (even_iff_natCast_zmod2_eq_zero _).mp (hflat.1 v w hvw)] at htest
  exact (odd_iff_natCast_zmod2_eq_one _).mpr (by simpa [tripleNeighbors, Finset.inter_assoc] using htest)

/-- In a regular flat co-Eulerian graph of degree at least three, distinct vertices have distinct
neighbourhoods. -/
theorem IsFlatCoEulerian.ne_neighborFinset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 3 ≤ r)
    {u v : V} (huv : u ≠ v) :
    G.neighborFinset u ≠ G.neighborFinset v := by
  intro heq
  have hdeg_u : (G.neighborFinset u).card = r := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
  have hne_u : (G.neighborFinset u).Nonempty := Finset.card_pos.mp (by omega)
  rcases hne_u with ⟨x, hxu_mem⟩
  have hxv_mem : x ∈ G.neighborFinset v := heq ▸ hxu_mem
  have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp hxu_mem
  have hvx : G.Adj v x := (SimpleGraph.mem_neighborFinset G v x).mp hxv_mem
  have hdeg_x : (G.neighborFinset x).card = r := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
  let rem := ((G.neighborFinset x).erase u).erase v
  have hrem_pos : 0 < rem.card := by
    have hcard_u : ((G.neighborFinset x).erase u).card = r - 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G x u).mpr hux.symm), hdeg_x]
    have hv_in : v ∈ (G.neighborFinset x).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, (SimpleGraph.mem_neighborFinset G x v).mpr hvx.symm⟩
    have hcard_v : rem.card = r - 2 := by
      rw [Finset.card_erase_of_mem hv_in, hcard_u]
      omega
    omega
  rcases Finset.card_pos.mp hrem_pos with ⟨w, hw_mem⟩
  have hwv : w ≠ v := (Finset.mem_erase.mp hw_mem).1
  have hw_er_u := (Finset.mem_erase.mp hw_mem).2
  have hwu : w ≠ u := (Finset.mem_erase.mp hw_er_u).1
  have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp (Finset.mem_erase.mp hw_er_u).2
  have hx_triple : x ∈ tripleNeighbors G u v w :=
    mem_tripleNeighbors.mpr ⟨hux, hvx, hxw.symm⟩
  have hodd := hflat.odd_tripleNeighbors huv hwu.symm hwv.symm ⟨x, hx_triple⟩
  have htriple_eq : tripleNeighbors G u v w = commonNeighbors G u w := by
    simp [tripleNeighbors, commonNeighbors, heq, Finset.inter_self]
  rw [htriple_eq] at hodd
  have heven := hflat.1 u w hwu.symm
  exact (Nat.not_even_iff_odd.mpr hodd) heven

private lemma sum_offDiag_even_of_symm (f : V → V → ℕ) (hsym : ∀ u v, f u v = f v u) :
    Even (∑ u : V, ∑ v ∈ Finset.univ.erase u, f u v) := by
  let orderEquiv : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hsplit :
      ∀ u : V,
        ∑ v ∈ Finset.univ.erase u, f u v =
          (∑ v : V, if orderEquiv u < orderEquiv v then f u v else 0) +
          (∑ v : V, if orderEquiv v < orderEquiv u then f u v else 0) := by
    intro u
    rw [← Finset.sum_add_distrib]
    have herase :
        ∑ v ∈ Finset.univ.erase u, f u v = ∑ v : V, if v ≠ u then f u v else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp
    rw [herase]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hvu : v = u
    · subst hvu; simp
    · have hne : orderEquiv u ≠ orderEquiv v := fun h => hvu (orderEquiv.injective h).symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnot : ¬ orderEquiv v < orderEquiv u := not_lt.mpr (le_of_lt hlt)
        simp [hvu, hlt, hnot]
      · have hnot : ¬ orderEquiv u < orderEquiv v := not_lt.mpr (le_of_lt hgt)
        simp [hvu, hgt, hnot]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ u : V, ∑ v : V, if orderEquiv v < orderEquiv u then f u v else 0) =
      (∑ u : V, ∑ v : V, if orderEquiv u < orderEquiv v then f u v else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    rw [hsym u v]
  rw [hswap]
  exact ⟨_, rfl⟩

/-- Any connected odd-order flat co-Eulerian graph of order at least three is Eulerian, has degree
divisible by four, and has square-zero `𝔽₂`-adjacency matrix. -/
theorem IsFlatCoEulerian.odd_order_eulerian_and_four_dvd
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G)
    (hodd : Odd (Fintype.card V)) (hcard : 3 ≤ Fintype.card V)
    {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    IsEulerian G ∧ Even r ∧ 4 ∣ r ∧ adjMatrixZ2 G * adjMatrixZ2 G = 0 := by
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsum_deg : ∑ v : V, G.degree v = Fintype.card V * r := by
    have hdeg : ∀ v : V, G.degree v = r := hreg
    simp [hdeg]
  rw [hsum_deg] at hhand
  have heven_prod : Even (Fintype.card V * r) := ⟨G.edgeFinset.card, by omega⟩
  have heven_r : Even r := by
    rcases Nat.even_mul.mp heven_prod with hcard_even | hr_even
    · exact absurd hcard_even (Nat.not_even_iff_odd.mpr hodd)
    · exact hr_even
  have heul : IsEulerian G := by
    intro u
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    exact heven_r
  have hsq : adjMatrixZ2 G * adjMatrixZ2 G = 0 := adjMatrixZ2_sq_eq_zero G heul hflat.1
  -- Show `1 ≤ r` from connectedness and `3 ≤ Fintype.card V`.
  have hr_pos : 1 ≤ r := by
    obtain ⟨r', hreg', hr'_pos⟩ := hflat.exists_regular_degree hconn (by omega)
    let root : V := hconn.nonempty.some
    have hreq : r = r' := (hreg root).symm.trans (hreg' root)
    omega
  -- Double-count ordered 2-paths `(u, v, w)` with `v ≠ w`, `G.Adj u v`, `G.Adj u w`.
  have hdouble_left :
      Fintype.card V * (r * (r - 1)) =
        ∑ u : V, ∑ v : V, ∑ w ∈ Finset.univ.erase v,
          if G.Adj u v ∧ G.Adj u w then 1 else 0 := by
    have hinner :
        ∀ u : V,
          r * (r - 1) =
            ∑ v : V, ∑ w ∈ Finset.univ.erase v,
              if G.Adj u v ∧ G.Adj u w then 1 else 0 := by
      intro u
      have hdeg_u : (G.neighborFinset u).card = r := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
      have hrew_v :
          ∑ v : V, ∑ w ∈ Finset.univ.erase v, (if G.Adj u v ∧ G.Adj u w then 1 else 0) =
            ∑ v ∈ G.neighborFinset u, ((G.neighborFinset u).erase v).card := by
        have hstep :
            ∀ v : V,
              (∑ w ∈ Finset.univ.erase v, if G.Adj u v ∧ G.Adj u w then 1 else 0) =
                if v ∈ G.neighborFinset u then ((G.neighborFinset u).erase v).card else 0 := by
          intro v
          by_cases huv : G.Adj u v
          · have hv_mem : v ∈ G.neighborFinset u :=
              (SimpleGraph.mem_neighborFinset G u v).mpr huv
            rw [ite_eq_left hv_mem]
            have hfilt :
                (Finset.univ.erase v).filter (fun w => G.Adj u v ∧ G.Adj u w) =
                  (G.neighborFinset u).erase v := by
              ext w
              simp [huv]
            rw [Finset.sum_boole, Nat.cast_id, hfilt]
          · have hv_not : v ∉ G.neighborFinset u := by
              simp [huv]
            rw [ite_eq_right hv_not]
            simp [huv]
        simp_rw [hstep]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hrew_v]
      have hconst :
          ∀ v ∈ G.neighborFinset u, ((G.neighborFinset u).erase v).card = r - 1 := by
        intro v hv
        rw [Finset.card_erase_of_mem hv, hdeg_u]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hdeg_u]
    simp_rw [← hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hdouble_right :
      (∑ u : V, ∑ v : V, ∑ w ∈ Finset.univ.erase v,
          if G.Adj u v ∧ G.Adj u w then 1 else 0) =
        ∑ v : V, ∑ w ∈ Finset.univ.erase v, (commonNeighbors G v w).card := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hfilt :
        Finset.univ.filter (fun u : V => G.Adj u v ∧ G.Adj u w) = commonNeighbors G v w := by
      ext u
      simp [G.adj_comm]
    rw [Finset.sum_boole, Nat.cast_id, hfilt]
  have hcount :
      Fintype.card V * (r * (r - 1)) =
        ∑ v : V, ∑ w ∈ Finset.univ.erase v, (commonNeighbors G v w).card :=
    hdouble_left.trans hdouble_right
  let halfCodeg : V → V → ℕ := fun v w => (commonNeighbors G v w).card / 2
  have hhalf_sum :
      ∑ v : V, ∑ w ∈ Finset.univ.erase v, (commonNeighbors G v w).card =
        2 * ∑ v : V, ∑ w ∈ Finset.univ.erase v, halfCodeg v w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hvw : v ≠ w := (Finset.mem_erase.mp hw).1.symm
    rcases hflat.1 v w hvw with ⟨k, hk⟩
    dsimp [halfCodeg]
    omega
  have hhalf_even : Even (∑ v : V, ∑ w ∈ Finset.univ.erase v, halfCodeg v w) :=
    sum_offDiag_even_of_symm halfCodeg (fun u v => by simp [halfCodeg, commonNeighbors_comm])
  have hfour_dvd_prod : 4 ∣ Fintype.card V * (r * (r - 1)) := by
    rcases hhalf_even with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hcount, hhalf_sum, hm]
    omega
  have hfour_dvd_r : 4 ∣ r := by
    rcases heven_r with ⟨halfDeg, hhalfDeg⟩
    have hhalfDeg_pos : 1 ≤ halfDeg := by omega
    have htwo_dvd : 2 ∣ Fintype.card V * (halfDeg * (r - 1)) := by
      rcases hfour_dvd_prod with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have heq : Fintype.card V * ((halfDeg + halfDeg) * (r - 1)) = 4 * q := by
        simpa [hhalfDeg] using hq
      have hmul : 2 * (Fintype.card V * (halfDeg * (r - 1))) = 2 * (2 * q) := by
        calc 2 * (Fintype.card V * (halfDeg * (r - 1)))
            = Fintype.card V * ((halfDeg + halfDeg) * (r - 1)) := by ring
          _ = 4 * q := heq
          _ = 2 * (2 * q) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul
    have heven_sub : Even (Fintype.card V * (halfDeg * (r - 1))) :=
      even_iff_two_dvd.mpr htwo_dvd
    have hodd_rm : Odd (r - 1) := ⟨halfDeg - 1, by omega⟩
    have heven_halfDeg : Even halfDeg := by
      rcases Nat.even_mul.mp heven_sub with hcard_even | hrest
      · exact absurd hcard_even (Nat.not_even_iff_odd.mpr hodd)
      · rcases Nat.even_mul.mp hrest with hhalf_even' | hrm_even
        · exact hhalf_even'
        · exact absurd hrm_even (Nat.not_even_iff_odd.mpr hodd_rm)
    rcases heven_halfDeg with ⟨quarterDeg, hq⟩
    exact ⟨quarterDeg, by omega⟩
  exact ⟨heul, heven_r, hfour_dvd_r, hsq⟩

end RegularityAndTriples

section RankBoundsZModTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_offDiag_zmod2_eq_zero (f : V → V → ZMod 2)
    (hsym : ∀ u v, f u v = f v u) (hdiag : ∀ u, f u u = 0) :
    ∑ u : V, ∑ v : V, f u v = 0 := by
  let orderEquiv : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hsplit :
      ∀ u v : V,
        f u v =
          (if orderEquiv u < orderEquiv v then f u v else 0) +
          (if orderEquiv v < orderEquiv u then f u v else 0) := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp [hdiag u]
    · have hne : orderEquiv u ≠ orderEquiv v := fun h => huv (orderEquiv.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnot : ¬ orderEquiv v < orderEquiv u := not_lt.mpr (le_of_lt hlt)
        simp [hlt, hnot]
      · have hnot : ¬ orderEquiv u < orderEquiv v := not_lt.mpr (le_of_lt hgt)
        simp [hgt, hnot]
  have hsum_split :
      (∑ u : V, ∑ v : V, f u v) =
        (∑ u : V, ∑ v : V, if orderEquiv u < orderEquiv v then f u v else 0) +
        (∑ u : V, ∑ v : V, if orderEquiv v < orderEquiv u then f u v else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hsplit u v
  have hswap :
      (∑ u : V, ∑ v : V, if orderEquiv v < orderEquiv u then f u v else 0) =
      (∑ u : V, ∑ v : V, if orderEquiv u < orderEquiv v then f u v else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    rw [hsym u v]
  rw [hsum_split, hswap]
  exact zmod2_add_self _

private noncomputable def restrictBilinear
    (B : (V → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (U : Submodule (ZMod 2) (V → ZMod 2)) :
    U →ₗ[ZMod 2] U →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) (fun x y : U => B x.1 y.1)
    (fun x y z => by simp)
    (fun c x y => by simp)
    (fun x y z => by simp)
    (fun c x y => by simp)

private lemma alternating_bilinear_even_finrank
    (B : (V → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (halt : ∀ x : V → ZMod 2, B x x = 0) :
    ∀ (d : ℕ) (U : Submodule (ZMod 2) (V → ZMod 2)),
      Module.finrank (ZMod 2) U = d →
      Even (Module.finrank (ZMod 2) (LinearMap.range (restrictBilinear B U))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsym : ∀ x y : V → ZMod 2, B x y = B y x := by
    intro x y
    have hzero : B (x + y) (x + y) = 0 := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at hzero
    exact ((zmod2_add_eq_zero_iff (B y x) (B x y)).mp hzero).symm
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro U hU
    by_cases htriv : ∀ x ∈ U, ∀ y ∈ U, B x y = 0
    · have hzero_map : restrictBilinear B U = 0 := by
        ext x y
        exact htriv x.1 x.2 y.1 y.2
      rw [hzero_map, LinearMap.range_zero, finrank_bot]
      exact ⟨0, rfl⟩
    · push Not at htriv
      rcases htriv with ⟨a, haU, b, hbU, hab_ne⟩
      have hab : B a b = 1 := by
        rcases zmod2_eq_zero_or_one (B a b) with h | h
        · exact absurd h hab_ne
        · exact h
      have hba : B b a = 1 := (hsym b a).trans hab
      let pairMap : U →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
        { toFun := fun x => (B a x.1, B b x.1)
          map_add' := fun x y => by simp
          map_smul' := fun c x => by simp }
      have hpair_surj : Function.Surjective pairMap := by
        rintro ⟨p, q⟩
        refine ⟨⟨q • a + p • b, U.add_mem (U.smul_mem q haU) (U.smul_mem p hbU)⟩, ?_⟩
        ext <;> simp [pairMap, halt, hab, hba]
      have hrange_pair : Module.finrank (ZMod 2) (LinearMap.range pairMap) = 2 := by
        rw [LinearMap.range_eq_top.mpr hpair_surj, finrank_top,
          Module.finrank_prod, Module.finrank_self]
      have hrn_pair := LinearMap.finrank_range_add_finrank_ker pairMap
      rw [hrange_pair, hU] at hrn_pair
      let U' : Submodule (ZMod 2) (V → ZMod 2) := (LinearMap.ker pairMap).map U.subtype
      have hU'_dim : Module.finrank (ZMod 2) U' = d - 2 := by
        have heq :
            Module.finrank (ZMod 2) (LinearMap.ker pairMap) = Module.finrank (ZMod 2) U' :=
          (Submodule.equivMapOfInjective U.subtype U.injective_subtype
            (LinearMap.ker pairMap)).finrank_eq
        omega
      have hU'_lt : Module.finrank (ZMod 2) U' < d := by omega
      have hU'_even := ih (Module.finrank (ZMod 2) U') hU'_lt U' rfl
      -- Compare the kernels of `restrictBilinear B U` and `restrictBilinear B U'` inside `V → ZMod 2`.
      have hker_map_eq :
          (LinearMap.ker (restrictBilinear B U)).map U.subtype =
            (LinearMap.ker (restrictBilinear B U')).map U'.subtype := by
        ext x
        simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
        constructor
        · rintro ⟨⟨x', hx'U⟩, hker_x', rfl⟩
          have hBx : ∀ y ∈ U, B x' y = 0 := by
            intro y hy
            have := LinearMap.congr_fun hker_x' ⟨y, hy⟩
            simpa [restrictBilinear] using this
          have hx'U' : x' ∈ U' := by
            refine ⟨⟨x', hx'U⟩, ?_, rfl⟩
            change pairMap ⟨x', hx'U⟩ = 0
            ext
            · simp [pairMap, hsym a x', hBx a haU]
            · simp [pairMap, hsym b x', hBx b hbU]
          refine ⟨⟨x', hx'U'⟩, ?_, rfl⟩
          ext ⟨y, hyU'⟩
          rcases hyU' with ⟨⟨y', hy'U⟩, _, rfl⟩
          simpa [restrictBilinear] using hBx y' hy'U
        · rintro ⟨⟨x', hx'U'⟩, hker_x', rfl⟩
          rcases hx'U' with ⟨⟨x'', hx''U⟩, hpair_x'', hxeq⟩
          dsimp at hxeq
          subst hxeq
          have hax : B a x'' = 0 := congr_arg Prod.fst hpair_x''
          have hbx : B b x'' = 0 := congr_arg Prod.snd hpair_x''
          have hBx' : ∀ y ∈ U', B x'' y = 0 := by
            intro y hy
            have := LinearMap.congr_fun hker_x' ⟨y, hy⟩
            simpa [restrictBilinear] using this
          refine ⟨⟨x'', hx''U⟩, ?_, rfl⟩
          ext ⟨y, hyU⟩
          let yProj : V → ZMod 2 := y + B b y • a + B a y • b
          have hyProj_U : yProj ∈ U :=
            U.add_mem (U.add_mem hyU (U.smul_mem _ haU)) (U.smul_mem _ hbU)
          have hyProj_U' : yProj ∈ U' := by
            refine ⟨⟨yProj, hyProj_U⟩, ?_, rfl⟩
            change pairMap ⟨yProj, hyProj_U⟩ = 0
            ext
            · simp [pairMap, yProj, halt, hab, zmod2_add_self]
            · simp [pairMap, yProj, halt, hba, zmod2_add_self]
          have hzero := hBx' yProj hyProj_U'
          simp only [yProj, map_add, map_smul, smul_eq_mul, hsym x'' a, hsym x'' b,
            hax, hbx, mul_zero, add_zero] at hzero
          simpa [restrictBilinear] using hzero
      have hker_dim_eq :
          Module.finrank (ZMod 2) (LinearMap.ker (restrictBilinear B U)) =
            Module.finrank (ZMod 2) (LinearMap.ker (restrictBilinear B U')) := by
        have hleft := (Submodule.equivMapOfInjective U.subtype U.injective_subtype
          (LinearMap.ker (restrictBilinear B U))).finrank_eq
        have hright := (Submodule.equivMapOfInjective U'.subtype U'.injective_subtype
          (LinearMap.ker (restrictBilinear B U'))).finrank_eq
        rw [hleft, hker_map_eq, ← hright]
      have hrn_U := LinearMap.finrank_range_add_finrank_ker (restrictBilinear B U)
      have hrn_U' := LinearMap.finrank_range_add_finrank_ker (restrictBilinear B U')
      rw [hU] at hrn_U
      rw [hU'_dim] at hrn_U'
      have hrange_eq :
          Module.finrank (ZMod 2) (LinearMap.range (restrictBilinear B U)) =
            Module.finrank (ZMod 2) (LinearMap.range (restrictBilinear B U')) + 2 := by
        omega
      rw [hrange_eq]
      rcases hU'_even with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

/-- Every symmetric zero-diagonal matrix over `ZMod 2` has even `𝔽₂`-rank. -/
theorem even_finrank_range_of_symm_zero_diag (M : Matrix V V (ZMod 2))
    (hsymm : Mᵀ = M) (hdiag : ∀ i : V, M i i = 0) :
    Even (Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hM_symm : ∀ i j : V, M i j = M j i := fun i j => by
    have := congr_fun (congr_fun hsymm j) i
    simpa [Matrix.transpose_apply] using this
  let B : (V → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.mk₂ (ZMod 2) (fun u v => dotProduct u (M.mulVec v))
      (fun uLeft uRight v => by simp [add_dotProduct])
      (fun c u v => by simp [smul_dotProduct])
      (fun u vLeft vRight => by simp [Matrix.mulVec_add, dotProduct_add])
      (fun c u v => by simp [Matrix.mulVec_smul, dotProduct_smul])
  have halt : ∀ u : V → ZMod 2, B u u = 0 := by
    intro u
    change ∑ i : V, u i * ∑ j : V, M i j * u j = 0
    have hrew :
        (∑ i : V, u i * ∑ j : V, M i j * u j) =
          ∑ i : V, ∑ j : V, M i j * (u i * u j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    refine sum_offDiag_zmod2_eq_zero (fun i j => M i j * (u i * u j)) ?_ ?_
    · intro i j
      rw [hM_symm i j, mul_comm (u i) (u j)]
    · intro i
      simp [hdiag i]
  have heven_top :=
    alternating_bilinear_even_finrank B halt
      (Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (V → ZMod 2))) ⊤ rfl
  have hker_eq :
      (LinearMap.ker (restrictBilinear B ⊤)).map
          (⊤ : Submodule (ZMod 2) (V → ZMod 2)).subtype =
        LinearMap.ker M.mulVecLin := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨x', _⟩, hker_x', rfl⟩
      ext i
      have hdot := LinearMap.congr_fun hker_x' ⟨Pi.single i 1, Submodule.mem_top⟩
      change dotProduct x' (M.mulVec (Pi.single i 1)) = 0 at hdot
      rw [Matrix.mulVec_single_one] at hdot
      have hcol : dotProduct x' (M.col i) = M.mulVec x' i := by
        simp only [dotProduct, Matrix.mulVec, Matrix.col_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hM_symm j i, mul_comm]
      simpa [Matrix.mulVecLin_apply, hcol] using hdot
    · intro hx
      refine ⟨⟨x, Submodule.mem_top⟩, ?_, rfl⟩
      ext ⟨z, _⟩
      change dotProduct x (M.mulVec z) = 0
      have hswap : dotProduct x (M.mulVec z) = dotProduct (M.mulVec x) z := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hM_symm j i]
        ring
      rw [hswap]
      have hx' : M.mulVec x = 0 := hx
      simp [hx']
  have hker_dim :
      Module.finrank (ZMod 2) (LinearMap.ker (restrictBilinear B ⊤)) =
        Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) := by
    rw [← hker_eq]
    exact (Submodule.equivMapOfInjective
      (⊤ : Submodule (ZMod 2) (V → ZMod 2)).subtype
      (⊤ : Submodule (ZMod 2) (V → ZMod 2)).injective_subtype
      (LinearMap.ker (restrictBilinear B ⊤))).finrank_eq
  have hrn_top := LinearMap.finrank_range_add_finrank_ker (restrictBilinear B ⊤)
  have hrn_M := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [finrank_top] at hrn_top
  have hrange_eq :
      Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) =
        Module.finrank (ZMod 2) (LinearMap.range (restrictBilinear B ⊤)) := by
    omega
  rwa [hrange_eq]

omit [DecidableEq V] in
/-- Any square-zero matrix over `ZMod 2` has `𝔽₂`-rank at most half its dimension. -/
theorem two_mul_finrank_range_le_of_sq_eq_zero (M : Matrix V V (ZMod 2))
    (hsq : M * M = 0) :
    2 * Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) ≤ Fintype.card V := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker M.mulVecLin := by
    rintro y ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, hsq, Matrix.zero_mulVec]
  have hmono := Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  omega

/-- The `𝔽₂`-adjacency matrix of any finite simple graph has even rank. -/
theorem adjMatrixZ2_even_rank (G : SimpleGraph V) [DecidableRel G.Adj] :
    Even (Module.finrank (ZMod 2) (LinearMap.range (adjMatrixZ2 G).mulVecLin)) :=
  even_finrank_range_of_symm_zero_diag (adjMatrixZ2 G) (adjMatrixZ2_symm G) (adjMatrixZ2_diag G)

/-- For any Eulerian co-Eulerian graph, twice the `𝔽₂`-rank of its adjacency matrix is at most
the number of vertices. -/
theorem adjMatrixZ2_two_mul_rank_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (heul : IsEulerian G) (hco : IsCoEulerian G) :
    2 * Module.finrank (ZMod 2) (LinearMap.range (adjMatrixZ2 G).mulVecLin) ≤ Fintype.card V :=
  two_mul_finrank_range_le_of_sq_eq_zero (adjMatrixZ2 G) (adjMatrixZ2_sq_eq_zero G heul hco)

end RankBoundsZModTwo

section CubicalCovering

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma transportMatrix_existsUnique_one
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {x v : V} (hxv : G.Adj x v) (y : G.neighborFinset x) :
    ∃! z : G.neighborFinset v, transportMatrix G x v z y = 1 := by
  have hxy : G.Adj x y.1 := (SimpleGraph.mem_neighborFinset G x y.1).mp y.2
  by_cases hvy : v = y.1
  · refine ⟨⟨x, (SimpleGraph.mem_neighborFinset G v x).mpr hxv.symm⟩, ?_, ?_⟩
    · simp [transportMatrix_apply, transportEntry, hvy]
    · intro z hz
      ext
      by_contra hzx
      have hvz : G.Adj v z.1 := (SimpleGraph.mem_neighborFinset G v z.1).mp z.2
      have hyz : G.Adj y.1 z.1 := hvy ▸ hvz
      have hxz : x ≠ z.1 := Ne.symm hzx
      simp only [transportMatrix_apply, transportEntry, hvy, ↓reduceIte, hxz, one_mul, hyz] at hz
      exact absurd hz (by decide)
  · have hx_mem : x ∈ commonNeighbors G v y.1 := mem_commonNeighbors.mpr ⟨hxv.symm, hxy.symm⟩
    have hcard_pos : 1 ≤ (commonNeighbors G v y.1).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
    have hcard_even : Even (commonNeighbors G v y.1).card := hflat.1 v y.1 hvy
    have hcard_le : (commonNeighbors G v y.1).card ≤ 2 := hcodeg v y.1 hvy
    have hcard_eq : (commonNeighbors G v y.1).card = 2 := by
      rcases hcard_even with ⟨k, hk⟩
      omega
    have herase_card : ((commonNeighbors G v y.1).erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hx_mem, hcard_eq]
    rcases Finset.card_eq_one.mp herase_card with ⟨w, hw_eq⟩
    have hw_in : w ∈ (commonNeighbors G v y.1).erase x := by
      rw [hw_eq]
      exact Finset.mem_singleton_self w
    have hwx : w ≠ x := (Finset.mem_erase.mp hw_in).1
    obtain ⟨hvw, hyw⟩ := mem_commonNeighbors.mp (Finset.mem_erase.mp hw_in).2
    refine ⟨⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr hvw⟩, ?_, ?_⟩
    · simp [transportMatrix_apply, transportEntry, hvy, hwx.symm, hyw]
    · intro z hz
      ext
      have hxz : x ≠ z.1 := by
        intro heq
        simp only [transportMatrix_apply, transportEntry, hvy, heq, ↓reduceIte, zero_mul,
          add_zero] at hz
        exact absurd hz (by decide)
      have hyz : G.Adj y.1 z.1 := by
        by_contra hnot
        simp only [transportMatrix_apply, transportEntry, hvy, hxz, hnot, ↓reduceIte,
          mul_zero, add_zero] at hz
        exact absurd hz (by decide)
      have hvz : G.Adj v z.1 := (SimpleGraph.mem_neighborFinset G v z.1).mp z.2
      have hz_in : z.1 ∈ (commonNeighbors G v y.1).erase x :=
        Finset.mem_erase.mpr ⟨hxz.symm, mem_commonNeighbors.mpr ⟨hvz, hyz⟩⟩
      rw [hw_eq, Finset.mem_singleton] at hz_in
      exact hz_in

private noncomputable def transportMap
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {x v : V} (hxv : G.Adj x v) (y : G.neighborFinset x) : G.neighborFinset v :=
  Classical.choose (transportMatrix_existsUnique_one hflat hcodeg hxv y).exists

private lemma transportMatrix_apply_transportMap
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {x v : V} (hxv : G.Adj x v) (y : G.neighborFinset x) :
    transportMatrix G x v (transportMap hflat hcodeg hxv y) y = 1 :=
  Classical.choose_spec (transportMatrix_existsUnique_one hflat hcodeg hxv y).exists

private lemma transportMap_unique
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {x v : V} (hxv : G.Adj x v) {y : G.neighborFinset x} {z : G.neighborFinset v}
    (hz : transportMatrix G x v z y = 1) :
    z = transportMap hflat hcodeg hxv y :=
  (transportMatrix_existsUnique_one hflat hcodeg hxv y).unique hz
    (transportMatrix_apply_transportMap hflat hcodeg hxv y)

private lemma transportMatrix_eq_ite_transportMap
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {x v : V} (hxv : G.Adj x v) (z : G.neighborFinset v) (y : G.neighborFinset x) :
    transportMatrix G x v z y = if z = transportMap hflat hcodeg hxv y then 1 else 0 := by
  by_cases hz : z = transportMap hflat hcodeg hxv y
  · rw [ite_eq_left hz, hz, transportMatrix_apply_transportMap]
  · rw [ite_eq_right hz]
    rcases zmod2_eq_zero_or_one (transportMatrix G x v z y) with hzero | hone
    · exact hzero
    · exact absurd (transportMap_unique hflat hcodeg hxv hone) hz

private lemma transportMap_self
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {x v : V} (hxv : G.Adj x v) :
    transportMap hflat hcodeg hxv ⟨v, (SimpleGraph.mem_neighborFinset G x v).mpr hxv⟩ =
      ⟨x, (SimpleGraph.mem_neighborFinset G v x).mpr hxv.symm⟩ := by
  symm
  refine transportMap_unique hflat hcodeg hxv ?_
  simp [transportMatrix_apply, transportEntry]

private lemma transportMap_mem_commonNeighbors_erase
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {x v : V} (hxv : G.Adj x v) {y : G.neighborFinset x} (hvy : v ≠ y.1) :
    (transportMap hflat hcodeg hxv y).1 ∈ (commonNeighbors G v y.1).erase x := by
  set z := transportMap hflat hcodeg hxv y
  have hone : transportEntry G x v y.1 z.1 = 1 :=
    transportMatrix_apply_transportMap hflat hcodeg hxv y
  have hxz : x ≠ z.1 := by
    intro heq
    simp only [transportEntry, hvy, heq, ↓reduceIte, zero_mul, add_zero] at hone
    exact absurd hone (by decide)
  have hyz : G.Adj y.1 z.1 := by
    by_contra hnot
    simp only [transportEntry, hvy, hxz, hnot, ↓reduceIte, mul_zero, add_zero] at hone
    exact absurd hone (by decide)
  have hvz : G.Adj v z.1 := (SimpleGraph.mem_neighborFinset G v z.1).mp z.2
  exact Finset.mem_erase.mpr ⟨hxz.symm, mem_commonNeighbors.mpr ⟨hvz, hyz⟩⟩

private lemma transport_mul_eq_ite_comp
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {x v b : V} (hxv : G.Adj x v) (hvb : G.Adj v b)
    (c : G.neighborFinset b) (y : G.neighborFinset x) :
    (transportMatrix G v b * transportMatrix G x v) c y =
      if c = transportMap hflat hcodeg hvb (transportMap hflat hcodeg hxv y) then 1 else 0 := by
  rw [Matrix.mul_apply]
  have hterm :
      ∀ z : G.neighborFinset v,
        transportMatrix G v b c z * transportMatrix G x v z y =
          if z = transportMap hflat hcodeg hxv y then
            (if c = transportMap hflat hcodeg hvb z then 1 else 0)
          else 0 := by
    intro z
    rw [transportMatrix_eq_ite_transportMap hflat hcodeg hvb c z,
      transportMatrix_eq_ite_transportMap hflat hcodeg hxv z y]
    by_cases hz : z = transportMap hflat hcodeg hxv y <;> simp [hz]
  simp_rw [hterm]
  simp

private lemma transportMap_involutive
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {x v : V} (hxv : G.Adj x v) (y : G.neighborFinset x) :
    transportMap hflat hcodeg hxv.symm (transportMap hflat hcodeg hxv y) = y := by
  have hret := congr_fun (congr_fun (hflat.transport_return_eq_one hxv) y) y
  rw [transport_mul_eq_ite_comp hflat hcodeg hxv hxv.symm y y, Matrix.one_apply_eq] at hret
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at hret
  exact absurd hret (by decide)

private noncomputable def transportEquiv
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {x v : V} (hxv : G.Adj x v) :
    G.neighborFinset x ≃ G.neighborFinset v where
  toFun := transportMap hflat hcodeg hxv
  invFun := transportMap hflat hcodeg hxv.symm
  left_inv := transportMap_involutive hflat hcodeg hxv
  right_inv := transportMap_involutive hflat hcodeg hxv.symm

private lemma transportMap_flat_comm
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {x v w b : V} (hxv : G.Adj x v) (hvb : G.Adj v b) (hxw : G.Adj x w) (hwb : G.Adj w b)
    (y : G.neighborFinset x) :
    transportMap hflat hcodeg hvb (transportMap hflat hcodeg hxv y) =
      transportMap hflat hcodeg hwb (transportMap hflat hcodeg hxw y) := by
  have hmat := ((isFlatCoEulerian_iff_transport_const G).mp hflat).2 x b v w
    (mem_commonNeighbors.mpr ⟨hxv, hvb.symm⟩)
    (mem_commonNeighbors.mpr ⟨hxw, hwb.symm⟩)
  set target := transportMap hflat hcodeg hvb (transportMap hflat hcodeg hxv y)
  have hentry := congr_fun (congr_fun hmat target) y
  rw [transport_mul_eq_ite_comp hflat hcodeg hxv hvb target y,
    transport_mul_eq_ite_comp hflat hcodeg hxw hwb target y, ite_eq_left rfl] at hentry
  by_contra hne
  rw [ite_eq_right hne] at hentry
  exact absurd hentry (by decide)

private lemma transportMap_self_val
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {x : V} (y : G.neighborFinset x) :
    (transportMap hflat hcodeg ((SimpleGraph.mem_neighborFinset G x y.1).mp y.2) y).1 = x := by
  rcases y with ⟨v, hv⟩
  exact congr_arg Subtype.val
    (transportMap_self hflat hcodeg ((SimpleGraph.mem_neighborFinset G x v).mp hv))

private lemma transportMap_val_eq_of_eq_target
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {x v w : V} (hvw : v = w) (hxv : G.Adj x v) (hxw : G.Adj x w)
    (y : G.neighborFinset x) :
    (transportMap hflat hcodeg hxv y).1 = (transportMap hflat hcodeg hxw y).1 := by
  subst hvw
  rfl

/-- A vertex together with a labelling of its neighbours by `Fin r`. -/
private abbrev FrameState (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :=
  Σ x : V, (Fin r ≃ G.neighborFinset x)

omit [DecidableEq V] in
private lemma frameState_ext {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    {s t : FrameState G r} (hvert : s.1 = t.1) (hframe : ∀ k : Fin r, (s.2 k).1 = (t.2 k).1) :
    s = t := by
  rcases s with ⟨x, ex⟩
  rcases t with ⟨y, ey⟩
  dsimp at hvert hframe
  subst hvert
  congr 1
  ext k
  exact hframe k

private noncomputable def cubeStep
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {r : ℕ} (i : Fin r) (s : FrameState G r) : FrameState G r :=
  ⟨(s.2 i).1,
    s.2.trans (transportEquiv hflat hcodeg ((SimpleGraph.mem_neighborFinset G s.1 _).mp (s.2 i).2))⟩

private lemma cubeStep_involutive
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {r : ℕ} (i : Fin r) (s : FrameState G r) :
    cubeStep hflat hcodeg i (cubeStep hflat hcodeg i s) = s := by
  have hxv : G.Adj s.1 (s.2 i).1 := (SimpleGraph.mem_neighborFinset G s.1 _).mp (s.2 i).2
  have hback_vert : ((cubeStep hflat hcodeg i s).2 i).1 = s.1 :=
    transportMap_self_val hflat hcodeg (s.2 i)
  refine frameState_ext hback_vert fun k => ?_
  have hback_adj : G.Adj (s.2 i).1 s.1 := hxv.symm
  have hstep_adj : G.Adj (s.2 i).1 ((cubeStep hflat hcodeg i s).2 i).1 :=
    (SimpleGraph.mem_neighborFinset G _ _).mp ((cubeStep hflat hcodeg i s).2 i).2
  change (transportMap hflat hcodeg hstep_adj
      (transportMap hflat hcodeg hxv (s.2 k))).1 = (s.2 k).1
  rw [transportMap_val_eq_of_eq_target hflat hcodeg hback_vert hstep_adj hback_adj,
    transportMap_involutive hflat hcodeg hxv (s.2 k)]

private lemma cubeStep_comm
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {r : ℕ} (i j : Fin r) (s : FrameState G r) :
    cubeStep hflat hcodeg i (cubeStep hflat hcodeg j s) =
      cubeStep hflat hcodeg j (cubeStep hflat hcodeg i s) := by
  by_cases hij : i = j
  · subst hij; rfl
  · set x := s.1
    set v := (s.2 i).1
    set w := (s.2 j).1
    have hxv : G.Adj x v := (SimpleGraph.mem_neighborFinset G x v).mp (s.2 i).2
    have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp (s.2 j).2
    have hvw_ne : v ≠ w := fun h => hij (s.2.injective (Subtype.ext h))
    set leftTarget := (transportMap hflat hcodeg hxw (s.2 i)).1
    set rightTarget := (transportMap hflat hcodeg hxv (s.2 j)).1
    have hleft_mem : leftTarget ∈ (commonNeighbors G v w).erase x := by
      have hm := transportMap_mem_commonNeighbors_erase hflat hcodeg hxw hvw_ne.symm
      rwa [commonNeighbors_comm G w v] at hm
    have hright_mem : rightTarget ∈ (commonNeighbors G v w).erase x :=
      transportMap_mem_commonNeighbors_erase hflat hcodeg hxv hvw_ne
    have hx_mem : x ∈ commonNeighbors G v w := mem_commonNeighbors.mpr ⟨hxv.symm, hxw.symm⟩
    have hcard_eq : (commonNeighbors G v w).card = 2 := by
      have hpos : 1 ≤ (commonNeighbors G v w).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
      have heven := hflat.1 v w hvw_ne
      have hle := hcodeg v w hvw_ne
      rcases heven with ⟨k, hk⟩
      omega
    have herase_card : ((commonNeighbors G v w).erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hx_mem, hcard_eq]
    rcases Finset.card_eq_one.mp herase_card with ⟨b, hb_eq⟩
    have hleft_eq_b : leftTarget = b := by
      rw [hb_eq, Finset.mem_singleton] at hleft_mem
      exact hleft_mem
    have hright_eq_b : rightTarget = b := by
      rw [hb_eq, Finset.mem_singleton] at hright_mem
      exact hright_mem
    have htarget_eq : leftTarget = rightTarget := hleft_eq_b.trans hright_eq_b.symm
    refine frameState_ext htarget_eq fun k => ?_
    have hwb : G.Adj w leftTarget :=
      (SimpleGraph.mem_neighborFinset G w leftTarget).mp (transportMap hflat hcodeg hxw (s.2 i)).2
    have hvb : G.Adj v rightTarget :=
      (SimpleGraph.mem_neighborFinset G v rightTarget).mp (transportMap hflat hcodeg hxv (s.2 j)).2
    change (transportMap hflat hcodeg hwb (transportMap hflat hcodeg hxw (s.2 k))).1 =
      (transportMap hflat hcodeg hvb (transportMap hflat hcodeg hxv (s.2 k))).1
    have hcomm :=
      transportMap_flat_comm hflat hcodeg hxw hwb hxv (htarget_eq.symm ▸ hvb) (s.2 k)
    rw [hcomm,
      transportMap_val_eq_of_eq_target hflat hcodeg htarget_eq (htarget_eq.symm ▸ hvb) hvb]

private noncomputable def cubeStepPow
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {r : ℕ} (i : Fin r) (c : ZMod 2) (s : FrameState G r) : FrameState G r :=
  if c = 0 then s else cubeStep hflat hcodeg i s

private lemma cubeStepPow_zero
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {r : ℕ} (i : Fin r) (s : FrameState G r) :
    cubeStepPow hflat hcodeg i 0 s = s := by
  simp [cubeStepPow]

private lemma cubeStepPow_one
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {r : ℕ} (i : Fin r) (s : FrameState G r) :
    cubeStepPow hflat hcodeg i 1 s = cubeStep hflat hcodeg i s := by
  simp [cubeStepPow]

private lemma cubeStepPow_add
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {r : ℕ} (i : Fin r) (c d : ZMod 2) (s : FrameState G r) :
    cubeStepPow hflat hcodeg i (c + d) s =
      cubeStepPow hflat hcodeg i c (cubeStepPow hflat hcodeg i d s) := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one d with rfl | rfl
  · simp [cubeStepPow]
  · simp [cubeStepPow]
  · simp [cubeStepPow]
  · have htwo : (1 : ZMod 2) + 1 = 0 := by decide
    rw [htwo, cubeStepPow_zero, cubeStepPow_one, cubeStepPow_one, cubeStep_involutive]

private lemma cubeStepPow_comm
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {r : ℕ} (i j : Fin r) (c d : ZMod 2) (s : FrameState G r) :
    cubeStepPow hflat hcodeg i c (cubeStepPow hflat hcodeg j d s) =
      cubeStepPow hflat hcodeg j d (cubeStepPow hflat hcodeg i c s) := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one d with rfl | rfl
  · simp [cubeStepPow]
  · simp [cubeStepPow]
  · simp [cubeStepPow]
  · simp only [cubeStepPow_one]
    exact cubeStep_comm hflat hcodeg i j s

private noncomputable def cubeActPrefix
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {r : ℕ} : (k : ℕ) → k ≤ r → (Fin r → ZMod 2) → FrameState G r → FrameState G r
  | 0, _, _, s => s
  | k + 1, hk, a, s =>
      cubeStepPow hflat hcodeg ⟨k, hk⟩ (a ⟨k, hk⟩)
        (cubeActPrefix hflat hcodeg k (Nat.le_of_succ_le hk) a s)

private lemma cubeActPrefix_comm_stepPow
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {r : ℕ} (k : ℕ) (hk : k ≤ r) (i : Fin r) (c : ZMod 2) (a : Fin r → ZMod 2)
    (s : FrameState G r) :
    cubeStepPow hflat hcodeg i c (cubeActPrefix hflat hcodeg k hk a s) =
      cubeActPrefix hflat hcodeg k hk a (cubeStepPow hflat hcodeg i c s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [cubeActPrefix]
      rw [cubeStepPow_comm, ih]

private lemma cubeActPrefix_add
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {r : ℕ} (k : ℕ) (hk : k ≤ r) (a b : Fin r → ZMod 2) (s : FrameState G r) :
    cubeActPrefix hflat hcodeg k hk (a + b) s =
      cubeActPrefix hflat hcodeg k hk a (cubeActPrefix hflat hcodeg k hk b s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [cubeActPrefix, Pi.add_apply]
      rw [ih, cubeStepPow_add, cubeActPrefix_comm_stepPow]

private lemma cubeActPrefix_single
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {r : ℕ} (k : ℕ) (hk : k ≤ r) (i : Fin r) (s : FrameState G r) :
    cubeActPrefix hflat hcodeg k hk (Pi.single i 1) s =
      if i.1 < k then cubeStep hflat hcodeg i s else s := by
  induction k with
  | zero => simp [cubeActPrefix]
  | succ k ih =>
      simp only [cubeActPrefix]
      rw [ih]
      by_cases hlt : i.1 < k
      · have hne : (⟨k, hk⟩ : Fin r) ≠ i := fun h => by
          have : k = i.1 := congr_arg Fin.val h
          omega
        have hlt_succ : i.1 < k + 1 := by omega
        rw [ite_eq_left hlt, ite_eq_left hlt_succ, Pi.single_eq_of_ne hne, cubeStepPow_zero]
      · by_cases heq : i.1 = k
        · have hfin : (⟨k, hk⟩ : Fin r) = i := Fin.ext heq.symm
          have hlt_succ : i.1 < k + 1 := by omega
          rw [ite_eq_right hlt, ite_eq_left hlt_succ, hfin, Pi.single_eq_same, cubeStepPow_one]
        · have hne : (⟨k, hk⟩ : Fin r) ≠ i := fun h => heq (congr_arg Fin.val h).symm
          have hnot_succ : ¬ i.1 < k + 1 := by omega
          rw [ite_eq_right hlt, ite_eq_right hnot_succ, Pi.single_eq_of_ne hne, cubeStepPow_zero]

private noncomputable def cubeAct
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {r : ℕ} (a : Fin r → ZMod 2) (s : FrameState G r) : FrameState G r :=
  cubeActPrefix hflat hcodeg r le_rfl a s

private lemma cubeAct_add_single
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2)
    {r : ℕ} (a : Fin r → ZMod 2) (i : Fin r) (s : FrameState G r) :
    cubeAct hflat hcodeg (a + Pi.single i 1) s = cubeStep hflat hcodeg i (cubeAct hflat hcodeg a s) := by
  rw [add_comm, cubeAct, cubeActPrefix_add, cubeActPrefix_single, ite_eq_left i.2]
  rfl

/-- Majid's cubical covering theorem: if a connected `r`-regular flat co-Eulerian graph has all
distinct-vertex codegrees at most two, then its vertex count divides `2 ^ r`. -/
theorem IsFlatCoEulerian.cubical_covering_dvd_pow
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G)
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (_hr : 1 ≤ r)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2) :
    Fintype.card V ∣ 2 ^ r := by
  let root : V := hconn.nonempty.some
  have hroot_card : Fintype.card (G.neighborFinset root) = r := by
    rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, hreg root]
  let startState : FrameState G r := ⟨root, (Fintype.equivFinOfCardEq hroot_card).symm⟩
  let cover : (Fin r → ZMod 2) → V := fun a => (cubeAct hflat hcodeg a startState).1
  let fiber : V → Finset (Fin r → ZMod 2) := fun u => Finset.univ.filter (fun a => cover a = u)
  -- For every edge `u ~ v`, lifting the edge direction gives a bijection `fiber u ≃ fiber v`.
  have hfiber_adj : ∀ {u v : V}, G.Adj u v → (fiber u).card = (fiber v).card := by
    intro u v huv
    let liftDir : ∀ {p q : V}, G.Adj p q → (a : Fin r → ZMod 2) → cover a = p → Fin r :=
      fun {p q} hpq a ha =>
        (cubeAct hflat hcodeg a startState).2.symm
          ⟨q, (SimpleGraph.mem_neighborFinset G _ q).mpr
            (by rw [show (cubeAct hflat hcodeg a startState).1 = p from ha]; exact hpq)⟩
    have hlift_cover :
        ∀ {p q : V} (hpq : G.Adj p q) (a : Fin r → ZMod 2) (ha : cover a = p),
          cover (a + Pi.single (liftDir hpq a ha) 1) = q := by
      intro p q hpq a ha
      change (cubeAct hflat hcodeg (a + Pi.single (liftDir hpq a ha) 1) startState).1 = q
      rw [cubeAct_add_single]
      change ((cubeAct hflat hcodeg a startState).2 (liftDir hpq a ha)).1 = q
      simp [liftDir]
    have hlift_dir_inv :
        ∀ {p q : V} (hpq : G.Adj p q) (a : Fin r → ZMod 2) (ha : cover a = p),
          liftDir hpq.symm (a + Pi.single (liftDir hpq a ha) 1) (hlift_cover hpq a ha) =
            liftDir hpq a ha := by
      intro p q hpq a ha
      set i := liftDir hpq a ha
      set st := cubeAct hflat hcodeg a startState
      change (cubeAct hflat hcodeg (a + Pi.single i 1) startState).2.symm _ = i
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      have hact : cubeAct hflat hcodeg (a + Pi.single i 1) startState = cubeStep hflat hcodeg i st :=
        cubeAct_add_single hflat hcodeg a i startState
      have hstep_val : ((cubeAct hflat hcodeg (a + Pi.single i 1) startState).2 i).1 =
          ((cubeStep hflat hcodeg i st).2 i).1 := by
        rw [hact]
      rw [hstep_val]
      exact ((transportMap_self_val hflat hcodeg (st.2 i)).trans ha).symm
    have hadd_cancel : ∀ (a : Fin r → ZMod 2) (i : Fin r),
        a + Pi.single i 1 + Pi.single i 1 = a := by
      intro a i
      ext k
      simp only [Pi.add_apply]
      rw [add_assoc, zmod2_add_self, add_zero]
    let fiberEquiv : fiber u ≃ fiber v :=
      { toFun := fun a =>
          ⟨a.1 + Pi.single (liftDir huv a.1 (Finset.mem_filter.mp a.2).2) 1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift_cover huv a.1 (Finset.mem_filter.mp a.2).2⟩⟩
        invFun := fun b =>
          ⟨b.1 + Pi.single (liftDir huv.symm b.1 (Finset.mem_filter.mp b.2).2) 1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift_cover huv.symm b.1 (Finset.mem_filter.mp b.2).2⟩⟩
        left_inv := fun a => by
          ext : 1
          dsimp
          rw [hlift_dir_inv huv a.1 (Finset.mem_filter.mp a.2).2, hadd_cancel]
        right_inv := fun b => by
          ext : 1
          dsimp
          rw [hlift_dir_inv huv.symm b.1 (Finset.mem_filter.mp b.2).2, hadd_cancel] }
    have hcard := Fintype.card_congr fiberEquiv
    simpa only [Fintype.card_coe] using hcard
  have hfiber_walk : ∀ {u v : V}, G.Walk u v → (fiber u).card = (fiber v).card := by
    intro u v p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hfiber_adj hadj).trans ih
  have hfiber_const : ∀ u : V, (fiber u).card = (fiber root).card := by
    intro u
    rcases hconn root u with ⟨p⟩
    exact (hfiber_walk p).symm
  have hpartition :
      (Finset.univ : Finset (Fin r → ZMod 2)).card = ∑ u : V, (fiber u).card := by
    simpa [fiber] using
      (Finset.card_eq_sum_card_fiberwise
        (f := cover) (s := (Finset.univ : Finset (Fin r → ZMod 2))) (t := (Finset.univ : Finset V))
        (fun a _ => Finset.mem_univ (cover a)))
  have hcube_card : (Finset.univ : Finset (Fin r → ZMod 2)).card = 2 ^ r := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨(fiber root).card, ?_⟩
  rw [← hcube_card, hpartition]
  simp_rw [hfiber_const]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Every connected odd-order flat co-Eulerian graph of order at least three has degree at least
eight (ruling out degree four via the cubical covering theorem). -/
theorem IsFlatCoEulerian.odd_order_deg_ge_eight
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G)
    (hodd : Odd (Fintype.card V)) (hcard : 3 ≤ Fintype.card V)
    {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    8 ≤ r := by
  have hfour_dvd : 4 ∣ r := (hflat.odd_order_eulerian_and_four_dvd hconn hodd hcard hreg).2.2.1
  have hr_pos : 1 ≤ r := by
    obtain ⟨r', hreg', hr'_pos⟩ := hflat.exists_regular_degree hconn (by omega)
    let root : V := hconn.nonempty.some
    have hreq : r = r' := (hreg root).symm.trans (hreg' root)
    omega
  by_contra hlt
  have hr_eq_four : r = 4 := by
    rcases hfour_dvd with ⟨k, hk⟩
    omega
  have hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2 := by
    intro u v huv
    have hdeg_u : (G.neighborFinset u).card = 4 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u, hr_eq_four]
    have hdeg_v : (G.neighborFinset v).card = 4 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v, hr_eq_four]
    have hle : (commonNeighbors G u v).card ≤ 4 := by
      calc (commonNeighbors G u v).card
          ≤ (G.neighborFinset u).card := Finset.card_le_card Finset.inter_subset_left
        _ = 4 := hdeg_u
    have hne_four : (commonNeighbors G u v).card ≠ 4 := by
      intro hEq
      have hleft : commonNeighbors G u v = G.neighborFinset u :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hright : commonNeighbors G u v = G.neighborFinset v :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hflat.ne_neighborFinset hreg (by omega) huv (hleft.symm.trans hright)
    have heven := hflat.1 u v huv
    rcases heven with ⟨m, hm⟩
    omega
  have hdvd : Fintype.card V ∣ 2 ^ r :=
    hflat.cubical_covering_dvd_pow hconn hreg hr_pos hcodeg
  obtain ⟨exp, _, hcard_pow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  cases exp with
  | zero =>
      simp at hcard_pow
      omega
  | succ exp' =>
      have heven_card : Even (Fintype.card V) := by
        rw [hcard_pow, pow_succ']
        exact ⟨2 ^ exp', by ring⟩
      exact (Nat.not_even_iff_odd.mpr hodd) heven_card

end CubicalCovering

end FlatCoEulerianGraphs
