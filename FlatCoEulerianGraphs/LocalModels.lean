module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic

/-!
# Local Combinatorial Models for Flat Co-Eulerian Graphs

This module establishes self-contained finite combinatorial classifications and obstructions used in
the structural analysis of flat co-Eulerian graphs (studying Conjecture 4.7 of Shahn Majid,
*Quantum Riemannian geometries on graphs over `F_2`*, `arXiv:2611.39915v1`):

- **Local odd-square components**: classification of odd-square components of orders `3` (`K_3`)
  and `5` (`K_5` or bowtie), bipartite `3 × 3` odd-square incidence graphs (`C_6` halves), and the
  permitted sizes of triple-odd subsets in each model.
- **Orthonormal bases over `F_2^5`**: exact classification of `5`-element orthonormal subsets of
  `Fin 5 → ZMod 2` (standard basis of weight sum `5`, or nonstandard basis of weight sum `13`),
  incompatibility of two nonstandard bases, uniqueness of weight-`4` cross-compatible even vectors
  against a nonstandard basis, and the resulting total weight bound `≤ 31`.
- **Bowtie triple-leaf and disjoint-triangle obstructions**: upper bound `|W_3| ≤ 4` and rigidity
  for compatible triple-leaf signatures on a bowtie, and non-existence of two vertex-disjoint
  triangles in a graph covered by an independent set, a non-edge, and one apex vertex.
-/

set_option autoImplicit false

@[expose] public section

namespace FlatCoEulerianGraphs

/-! ### Auxiliary parity and finset lemmas -/

private lemma not_odd_of_even {n : ℕ} (he : Even n) (ho : Odd n) : False := by
  rcases he with ⟨a, ha⟩
  rcases ho with ⟨b, hb⟩
  omega

private lemma exists_not_mem_of_card_lt {α : Type*} [Fintype α] {s : Finset α}
    (h : s.card < Fintype.card α) : ∃ x : α, x ∉ s := by
  by_contra hall
  push Not at hall
  have hsub : (Finset.univ : Finset α) ⊆ s := fun x _ => hall x
  have hle : Fintype.card α ≤ s.card := by
    simpa using Finset.card_le_card hsub
  omega

private lemma filter_adj_subset_univ_erase {α : Type*} [Fintype α] [DecidableEq α]
    {adj : α → α → Prop} [DecidableRel adj] (hirrefl : ∀ u, ¬ adj u u) (u : α) :
    Finset.univ.filter (adj u) ⊆ Finset.univ.erase u := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true] at hx ⊢
  rintro rfl
  exact hirrefl x hx

/-! ### Part A: Finite local odd-square component classification -/

/-- A finite simple irreflexive symmetric adjacency relation where every vertex has positive even
degree and every pair of distinct vertices has an odd number of common neighbours. -/
def IsOddSquareGraph {α : Type*} [Fintype α]
    (adj : α → α → Prop) [DecidableRel adj] : Prop :=
  (∀ u, ¬ adj u u) ∧
  (∀ u v, adj u v → adj v u) ∧
  (∀ u, (Finset.univ.filter (adj u)).Nonempty ∧ Even (Finset.univ.filter (adj u)).card) ∧
  (∀ u v, u ≠ v → Odd (Finset.univ.filter (fun k => adj u k ∧ adj v k)).card)

/-- A subset `T` whose neighbourhood intersection with every vertex has size `0` or odd. -/
def IsTripleOddSubset {α : Type*}
    (adj : α → α → Prop) [DecidableRel adj] (T : Finset α) : Prop :=
  ∀ y : α, (T.filter (adj y)).card = 0 ∨ Odd (T.filter (adj y)).card

/-- A `5`-vertex bowtie graph centered at `c`: `c` is adjacent to every other vertex, and every
other vertex has degree `2`. -/
def IsBowtieGraph {α : Type*} [Fintype α]
    (adj : α → α → Prop) [DecidableRel adj] (c : α) : Prop :=
  (∀ u, ¬ adj u u) ∧
  (∀ u v, adj u v → adj v u) ∧
  (∀ u, u ≠ c → adj c u) ∧
  (∀ u, u ≠ c → (Finset.univ.filter (adj u)).card = 2)

/-- A finite bipartite incidence relation where every row and column has positive even weight and
every pair of distinct rows has odd overlap. -/
def IsOddSquareBipartite {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) [DecidableRel R] : Prop :=
  (∀ a, (Finset.univ.filter (R a)).Nonempty ∧ Even (Finset.univ.filter (R a)).card) ∧
  (∀ b, (Finset.univ.filter (fun a => R a b)).Nonempty ∧
    Even (Finset.univ.filter (fun a => R a b)).card) ∧
  (∀ a b, a ≠ b → Odd (Finset.univ.filter (fun y => R a y ∧ R b y)).card)

/-- Every vertex of a `3`-vertex odd-square graph has degree `2`. -/
theorem oddSquareGraph_card_three_deg {α : Type*} [Fintype α] [DecidableEq α]
    {adj : α → α → Prop} [DecidableRel adj]
    (hcard : Fintype.card α = 3) (hG : IsOddSquareGraph adj) (u : α) :
    (Finset.univ.filter (adj u)).card = 2 := by
  have hsub := filter_adj_subset_univ_erase hG.1 u
  have hle : (Finset.univ.filter (adj u)).card ≤ 2 := by
    have hcard_sub := Finset.card_le_card hsub
    have hcard_erase : (Finset.univ.erase u).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
    omega
  have hpos : 0 < (Finset.univ.filter (adj u)).card := Finset.card_pos.mpr (hG.2.2.1 u).1
  rcases (hG.2.2.1 u).2 with ⟨k, hk⟩
  omega

/-- Every `3`-vertex odd-square graph is complete (`K_3`). -/
theorem oddSquareGraph_card_three_complete {α : Type*} [Fintype α] [DecidableEq α]
    {adj : α → α → Prop} [DecidableRel adj]
    (hcard : Fintype.card α = 3) (hG : IsOddSquareGraph adj) :
    ∀ u v : α, u ≠ v → adj u v := by
  intro u v huv
  have hsub := filter_adj_subset_univ_erase hG.1 u
  have hdeg := oddSquareGraph_card_three_deg hcard hG u
  have herase : (Finset.univ.erase u).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
  have heq : Finset.univ.filter (adj u) = Finset.univ.erase u :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hv : v ∈ Finset.univ.filter (adj u) := by
    rw [heq]
    exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  exact (Finset.mem_filter.mp hv).2

/-- In any complete graph of odd order at least `3`, every triple-odd subset has size at most `1`. -/
theorem tripleOddSubset_complete_card_le_one {α : Type*} [Fintype α] [DecidableEq α]
    {adj : α → α → Prop} [DecidableRel adj] {T : Finset α}
    (hge : 3 ≤ Fintype.card α) (hodd : Odd (Fintype.card α))
    (hirrefl : ∀ u, ¬ adj u u) (hcomp : ∀ u v, u ≠ v → adj u v)
    (hT : IsTripleOddSubset adj T) :
    T.card ≤ 1 := by
  by_contra hgt
  have htwo : 2 ≤ T.card := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hfilter_y : T.filter (adj y) = T.erase y := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hxT, hyx⟩
      refine ⟨?_, hxT⟩
      rintro rfl
      exact hirrefl x hyx
    · rintro ⟨hxy, hxT⟩
      exact ⟨hxT, hcomp y x hxy.symm⟩
  have hcard_y : (T.filter (adj y)).card = T.card - 1 := by
    rw [hfilter_y, Finset.card_erase_of_mem hy]
  have hodd_pred : Odd (T.card - 1) := by
    rcases hT y with hzero | hodd_y
    · omega
    · rwa [hcard_y] at hodd_y
  have hle_univ : T.card ≤ Fintype.card α := Finset.card_le_univ T
  rcases Nat.eq_or_lt_of_le hle_univ with hfull | hlt
  · rw [hfull] at hodd_pred
    rcases hodd with ⟨a, ha⟩
    rcases hodd_pred with ⟨b, hb⟩
    omega
  · obtain ⟨z, hz⟩ := exists_not_mem_of_card_lt hlt
    have hfilter_z : T.filter (adj z) = T := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hxT
      have hzx : z ≠ x := fun h => hz (h ▸ hxT)
      exact hcomp z x hzx
    have hodd_T : Odd T.card := by
      rcases hT z with hzero | hodd_z
      · rw [hfilter_z] at hzero
        omega
      · rwa [hfilter_z] at hodd_z
    rcases hodd_T with ⟨a, ha⟩
    rcases hodd_pred with ⟨b, hb⟩
    omega

private lemma oddSquareGraph_card_five_deg_two_or_four {α : Type*} [Fintype α] [DecidableEq α]
    {adj : α → α → Prop} [DecidableRel adj]
    (hcard : Fintype.card α = 5) (hG : IsOddSquareGraph adj) (u : α) :
    (Finset.univ.filter (adj u)).card = 2 ∨ (Finset.univ.filter (adj u)).card = 4 := by
  have hsub := filter_adj_subset_univ_erase hG.1 u
  have hle : (Finset.univ.filter (adj u)).card ≤ 4 := by
    have hcard_sub := Finset.card_le_card hsub
    have hcard_erase : (Finset.univ.erase u).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
    omega
  have hpos : 0 < (Finset.univ.filter (adj u)).card := Finset.card_pos.mpr (hG.2.2.1 u).1
  rcases (hG.2.2.1 u).2 with ⟨k, hk⟩
  omega

private lemma adj_of_deg_four_card_five {α : Type*} [Fintype α] [DecidableEq α]
    {adj : α → α → Prop} [DecidableRel adj]
    (hcard : Fintype.card α = 5) (hirrefl : ∀ u, ¬ adj u u)
    {u : α} (hdeg : (Finset.univ.filter (adj u)).card = 4) :
    ∀ v : α, v ≠ u → adj u v := by
  intro v hvu
  have hsub := filter_adj_subset_univ_erase hirrefl u
  have herase : (Finset.univ.erase u).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
  have heq : Finset.univ.filter (adj u) = Finset.univ.erase u :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hv : v ∈ Finset.univ.filter (adj u) := by
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
  exact (Finset.mem_filter.mp hv).2

/-- Every `5`-vertex odd-square graph is either complete (`K_5`) or a bowtie graph. -/
theorem oddSquareGraph_card_five_classification {α : Type*} [Fintype α] [DecidableEq α]
    {adj : α → α → Prop} [DecidableRel adj]
    (hcard : Fintype.card α = 5) (hG : IsOddSquareGraph adj) :
    (∀ u v : α, u ≠ v → adj u v) ∨ ∃ c : α, IsBowtieGraph adj c := by
  by_cases hall : ∀ u : α, (Finset.univ.filter (adj u)).card = 4
  · left
    intro u v huv
    exact adj_of_deg_four_card_five hcard hG.1 (hall u) v huv.symm
  · right
    push Not at hall
    obtain ⟨low, hlow_ne⟩ := hall
    have hlow_deg : (Finset.univ.filter (adj low)).card = 2 := by
      rcases oddSquareGraph_card_five_deg_two_or_four hcard hG low with h | h
      · exact h
      · exact (hlow_ne h).elim
    have hex_four : ∃ c : α, (Finset.univ.filter (adj c)).card = 4 := by
      by_contra hno_four
      push Not at hno_four
      have hall_two : ∀ u : α, (Finset.univ.filter (adj u)).card = 2 := fun u =>
        (oddSquareGraph_card_five_deg_two_or_four hcard hG u).resolve_right (hno_four u)
      obtain ⟨v, hv⟩ := (hG.2.2.1 low).1
      have hlv : adj low v := (Finset.mem_filter.mp hv).2
      have hne_lv : low ≠ v := fun h => hG.1 low (h ▸ hlv)
      have hcomm_odd : Odd (Finset.univ.filter (fun k => adj low k ∧ adj v k)).card :=
        hG.2.2.2 low v hne_lv
      have hcomm_pos : 0 < (Finset.univ.filter (fun k => adj low k ∧ adj v k)).card := by
        rcases hcomm_odd with ⟨k, hk⟩
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hcomm_pos
      have hlw : adj low w := (Finset.mem_filter.mp hw).2.1
      have hvw : adj v w := (Finset.mem_filter.mp hw).2.2
      have hne_lw : low ≠ w := fun h => hG.1 low (h ▸ hlw)
      have hne_vw : v ≠ w := fun h => hG.1 v (h ▸ hvw)
      have hN_low : Finset.univ.filter (adj low) = {v, w} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx
          · rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlv⟩
          · rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlw⟩
        · rw [hall_two low, Finset.card_pair hne_vw]
      have hN_v : Finset.univ.filter (adj v) = {low, w} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx
          · rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG.2.1 low v hlv⟩
          · rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
        · rw [hall_two v, Finset.card_pair hne_lw]
      have hN_w : Finset.univ.filter (adj w) = {low, v} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx
          · rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG.2.1 low w hlw⟩
          · rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG.2.1 v w hvw⟩
        · rw [hall_two w, Finset.card_pair hne_lv]
      have htri_lt : ({low, v, w} : Finset α).card < Fintype.card α := by
        have hle : ({low, v, w} : Finset α).card ≤ 3 := by
          calc ({low, v, w} : Finset α).card
              ≤ ({v, w} : Finset α).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({w} : Finset α).card + 1 + 1 := by
                have := Finset.card_insert_le v ({w} : Finset α); omega
            _ = 3 := by simp
        omega
      obtain ⟨x, hx⟩ := exists_not_mem_of_card_lt htri_lt
      have hx_ne_low : x ≠ low := fun h => hx (by simp [h])
      have hx_ne_v : x ≠ v := fun h => hx (by simp [h])
      have hx_ne_w : x ≠ w := fun h => hx (by simp [h])
      have hN_x_sub : Finset.univ.filter (adj x) ⊆ Finset.univ \ {low, v, w, x} := by
        intro k hk
        have hxk : adj x k := (Finset.mem_filter.mp hk).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (hk_eq | hk_eq | hk_eq | hk_eq)
        · rw [hk_eq] at hxk
          have hxN : x ∈ Finset.univ.filter (adj low) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG.2.1 x low hxk⟩
          rw [hN_low] at hxN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
          rcases hxN with hxv | hxw
          · exact hx_ne_v hxv
          · exact hx_ne_w hxw
        · rw [hk_eq] at hxk
          have hxN : x ∈ Finset.univ.filter (adj v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG.2.1 x v hxk⟩
          rw [hN_v] at hxN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
          rcases hxN with hxl | hxw
          · exact hx_ne_low hxl
          · exact hx_ne_w hxw
        · rw [hk_eq] at hxk
          have hxN : x ∈ Finset.univ.filter (adj w) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG.2.1 x w hxk⟩
          rw [hN_w] at hxN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
          rcases hxN with hxl | hxv
          · exact hx_ne_low hxl
          · exact hx_ne_v hxv
        · rw [hk_eq] at hxk
          exact hG.1 x hxk
      have hfour_card : ({low, v, w, x} : Finset α).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_lv, hne_lw, hx_ne_low.symm]),
            Finset.card_insert_of_notMem (by simp [hne_vw, hx_ne_v.symm]),
            Finset.card_pair hx_ne_w.symm]
      have hrem_card : (Finset.univ \ ({low, v, w, x} : Finset α)).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hfour_card]
      have hle_one : (Finset.univ.filter (adj x)).card ≤ 1 := by
        have := Finset.card_le_card hN_x_sub
        omega
      have := hall_two x
      omega
    obtain ⟨c, hc_deg⟩ := hex_four
    have huniq_four : ∀ d : α, (Finset.univ.filter (adj d)).card = 4 → d = c := by
      intro d hd_deg
      by_contra hdc
      have hlow_ne_c : low ≠ c := fun h => hlow_ne (h ▸ hc_deg)
      have hlow_ne_d : low ≠ d := fun h => hlow_ne (h ▸ hd_deg)
      have hlc : adj low c :=
        hG.2.1 c low (adj_of_deg_four_card_five hcard hG.1 hc_deg low hlow_ne_c)
      have hld : adj low d :=
        hG.2.1 d low (adj_of_deg_four_card_five hcard hG.1 hd_deg low hlow_ne_d)
      have hN_low : Finset.univ.filter (adj low) = {c, d} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlc⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hld⟩
        · rw [hlow_deg, Finset.card_pair (Ne.symm hdc)]
      have htriple_lt : ({c, d, low} : Finset α).card < Fintype.card α := by
        have hle : ({c, d, low} : Finset α).card ≤ 3 := by
          calc ({c, d, low} : Finset α).card
              ≤ ({d, low} : Finset α).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({low} : Finset α).card + 1 + 1 := by
                have := Finset.card_insert_le d ({low} : Finset α); omega
            _ = 3 := by simp
        omega
      obtain ⟨other, hother⟩ := exists_not_mem_of_card_lt htriple_lt
      have ho_c : other ≠ c := fun h => hother (by simp [h])
      have ho_d : other ≠ d := fun h => hother (by simp [h])
      have ho_low : other ≠ low := fun h => hother (by simp [h])
      have hoc : adj other c :=
        hG.2.1 c other (adj_of_deg_four_card_five hcard hG.1 hc_deg other ho_c)
      have hod : adj other d :=
        hG.2.1 d other (adj_of_deg_four_card_five hcard hG.1 hd_deg other ho_d)
      have hcomm_eq : Finset.univ.filter (fun k => adj low k ∧ adj other k) = {c, d} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hlk, _⟩
          have hkN : k ∈ Finset.univ.filter (adj low) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlk⟩
          rw [hN_low] at hkN
          simpa using hkN
        · rintro (rfl | rfl)
          · exact ⟨hlc, hoc⟩
          · exact ⟨hld, hod⟩
      have hodd_comm := hG.2.2.2 low other ho_low.symm
      rw [hcomm_eq, Finset.card_pair (Ne.symm hdc)] at hodd_comm
      exact not_odd_of_even (by decide : Even 2) hodd_comm
    refine ⟨c, hG.1, hG.2.1, ?_, ?_⟩
    · intro u huc
      exact adj_of_deg_four_card_five hcard hG.1 hc_deg u huc
    · intro u huc
      rcases oddSquareGraph_card_five_deg_two_or_four hcard hG u with h | h
      · exact h
      · exact (huc (huniq_four u h)).elim

private lemma bowtie_leaf_partner {α : Type*} [Fintype α] [DecidableEq α]
    {adj : α → α → Prop} [DecidableRel adj] {c : α}
    (hB : IsBowtieGraph adj c) {u : α} (huc : u ≠ c) :
    ∃ v : α, v ≠ c ∧ v ≠ u ∧ adj u v ∧
      Finset.univ.filter (adj u) = {c, v} ∧ Finset.univ.filter (adj v) = {c, u} := by
  have hcu : adj c u := hB.2.2.1 u huc
  have huc_adj : adj u c := hB.2.1 c u hcu
  have hc_mem : c ∈ Finset.univ.filter (adj u) := Finset.mem_filter.mpr ⟨Finset.mem_univ c, huc_adj⟩
  have hdeg_u : (Finset.univ.filter (adj u)).card = 2 := hB.2.2.2 u huc
  have herase_card : ((Finset.univ.filter (adj u)).erase c).card = 1 := by
    rw [Finset.card_erase_of_mem hc_mem, hdeg_u]
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.filter (adj u)).erase c).card)
  have hvc : v ≠ c := (Finset.mem_erase.mp hv).1
  have huv : adj u v := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
  have hvu_ne : v ≠ u := fun h => hB.1 u (h ▸ huv)
  have hN_u : Finset.univ.filter (adj u) = {c, v} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact hc_mem
      · rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
    · rw [hdeg_u, Finset.card_pair hvc.symm]
  have hN_v : Finset.univ.filter (adj v) = {c, u} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.2.1 c v (hB.2.2.1 v hvc)⟩
      · rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.2.1 u v huv⟩
    · rw [hB.2.2.2 v hvc, Finset.card_pair huc.symm]
  exact ⟨v, hvc, hvu_ne, huv, hN_u, hN_v⟩

/-- In a `5`-vertex bowtie centered at `c`, every triple-odd subset has size `0`, size `1`, or
size `3` not containing `c`. -/
theorem bowtie_tripleOddSubset_spec {α : Type*} [Fintype α] [DecidableEq α]
    {adj : α → α → Prop} [DecidableRel adj] {c : α} {T : Finset α}
    (hcard : Fintype.card α = 5) (hB : IsBowtieGraph adj c)
    (hT : IsTripleOddSubset adj T) :
    T.card = 0 ∨ T.card = 1 ∨ (T.card = 3 ∧ c ∉ T) := by
  have hfilter_c : T.filter (adj c) = T.erase c := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hxT, hcx⟩
      refine ⟨?_, hxT⟩
      rintro rfl
      exact hB.1 x hcx
    · rintro ⟨hxc, hxT⟩
      exact ⟨hxT, hB.2.2.1 x hxc⟩
  have herase_le : (T.erase c).card ≤ 4 := by
    have hsub : T.erase c ⊆ Finset.univ.erase c :=
      Finset.erase_subset_erase c (Finset.subset_univ T)
    have hcard_sub := Finset.card_le_card hsub
    have hcard_erase : (Finset.univ.erase c).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hcard]
    omega
  have herase_cases :
      (T.erase c).card = 0 ∨ (T.erase c).card = 1 ∨ (T.erase c).card = 3 := by
    rcases hT c with hzero | hodd
    · rw [hfilter_c] at hzero
      exact Or.inl hzero
    · rw [hfilter_c] at hodd
      rcases hodd with ⟨k, hk⟩
      omega
  by_cases hcT : c ∈ T
  · rcases herase_cases with hzero | hone | hthree
    · right; left
      have := Finset.card_erase_add_one hcT
      omega
    · exfalso
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hone
      have hu_mem : u ∈ T.erase c := by rw [hu_eq]; exact Finset.mem_singleton_self u
      have huc : u ≠ c := (Finset.mem_erase.mp hu_mem).1
      have huT : u ∈ T := (Finset.mem_erase.mp hu_mem).2
      obtain ⟨v, _, _, _, _, hNv⟩ := bowtie_leaf_partner hB huc
      have hTv : T.filter (adj v) = {c, u} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hvx⟩
          have hxN : x ∈ Finset.univ.filter (adj v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hvx⟩
          rw [hNv] at hxN
          simpa using hxN
        · rintro (hx | hx)
          · rw [hx]
            refine ⟨hcT, ?_⟩
            have hcN : c ∈ Finset.univ.filter (adj v) := by rw [hNv]; simp
            exact (Finset.mem_filter.mp hcN).2
          · rw [hx]
            refine ⟨huT, ?_⟩
            have huN : u ∈ Finset.univ.filter (adj v) := by rw [hNv]; simp
            exact (Finset.mem_filter.mp huN).2
      rcases hT v with hz | hodd
      · rw [hTv, Finset.card_pair huc.symm] at hz
        omega
      · rw [hTv, Finset.card_pair huc.symm] at hodd
        exact not_odd_of_even (by decide : Even 2) hodd
    · exfalso
      have hsub : T.erase c ⊆ Finset.univ.erase c :=
        Finset.erase_subset_erase c (Finset.subset_univ T)
      have hdiff_card : (Finset.univ.erase c \ T.erase c).card = 1 := by
        have hcard_erase : (Finset.univ.erase c).card = 4 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hcard]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard_erase, hthree]
      obtain ⟨missing, hmiss_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hmiss_mem : missing ∈ Finset.univ.erase c \ T.erase c := by
        rw [hmiss_eq]; exact Finset.mem_singleton_self missing
      have hmiss_ne_c : missing ≠ c := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmiss_mem).1).1
      have hmem_of_ne : ∀ w : α, w ≠ c → w ≠ missing → w ∈ T := by
        intro w hwc hwm
        by_contra hwT
        have hw_diff : w ∈ Finset.univ.erase c \ T.erase c :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwc, Finset.mem_univ w⟩,
            fun h => hwT (Finset.mem_erase.mp h).2⟩
        rw [hmiss_eq, Finset.mem_singleton] at hw_diff
        exact hwm hw_diff
      obtain ⟨partner, _, _, _, hN_miss, _⟩ := bowtie_leaf_partner hB hmiss_ne_c
      have hlt : ({c, missing, partner} : Finset α).card < Fintype.card α := by
        have hle : ({c, missing, partner} : Finset α).card ≤ 3 := by
          calc ({c, missing, partner} : Finset α).card
              ≤ ({missing, partner} : Finset α).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({partner} : Finset α).card + 1 + 1 := by
                have := Finset.card_insert_le missing ({partner} : Finset α); omega
            _ = 3 := by simp
        omega
      obtain ⟨u, hu_not⟩ := exists_not_mem_of_card_lt hlt
      have huc : u ≠ c := fun h => hu_not (by simp [h])
      have hum : u ≠ missing := fun h => hu_not (by simp [h])
      have hup : u ≠ partner := fun h => hu_not (by simp [h])
      obtain ⟨v, hvc, _, huv, hNu, _⟩ := bowtie_leaf_partner hB huc
      have hvm : v ≠ missing := by
        rintro rfl
        have huN : u ∈ Finset.univ.filter (adj v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hB.2.1 u v huv⟩
        rw [hN_miss] at huN
        simp only [Finset.mem_insert, Finset.mem_singleton] at huN
        rcases huN with rfl | rfl
        · exact huc rfl
        · exact hup rfl
      have hvT : v ∈ T := hmem_of_ne v hvc hvm
      have hTu : T.filter (adj u) = {c, v} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hux⟩
          have hxN : x ∈ Finset.univ.filter (adj u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hux⟩
          rw [hNu] at hxN
          simpa using hxN
        · rintro (hx | hx)
          · rw [hx]
            refine ⟨hcT, ?_⟩
            have hcN : c ∈ Finset.univ.filter (adj u) := by rw [hNu]; simp
            exact (Finset.mem_filter.mp hcN).2
          · rw [hx]
            exact ⟨hvT, huv⟩
      rcases hT u with hz | hodd
      · rw [hTu, Finset.card_pair hvc.symm] at hz
        omega
      · rw [hTu, Finset.card_pair hvc.symm] at hodd
        exact not_odd_of_even (by decide : Even 2) hodd
  · rw [Finset.erase_eq_of_notMem hcT] at herase_cases
    rcases herase_cases with hzero | hone | hthree
    · exact Or.inl hzero
    · exact Or.inr (Or.inl hone)
    · exact Or.inr (Or.inr ⟨hthree, hcT⟩)

/-- Every `3 × 3` odd-square bipartite incidence graph is `2`-regular on both sides and admits no
column subset of size `≥ 2` with all row intersections of size `0` or odd. -/
theorem oddSquareBipartite_card_three_deg_two {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} [DecidableRel R]
    (hα : Fintype.card α = 3) (hβ : Fintype.card β = 3)
    (hR : IsOddSquareBipartite R) :
    (∀ a : α, (Finset.univ.filter (R a)).card = 2) ∧
    (∀ b : β, (Finset.univ.filter (fun a => R a b)).card = 2) ∧
    (∀ T : Finset β,
      (∀ a : α, (T.filter (R a)).card = 0 ∨ Odd (T.filter (R a)).card) → T.card ≤ 1) := by
  have hrow : ∀ a : α, (Finset.univ.filter (R a)).card = 2 := by
    intro a
    have hle : (Finset.univ.filter (R a)).card ≤ 3 := by
      have := Finset.card_le_univ (Finset.univ.filter (R a))
      omega
    have hpos : 0 < (Finset.univ.filter (R a)).card := Finset.card_pos.mpr (hR.1 a).1
    rcases (hR.1 a).2 with ⟨k, hk⟩
    omega
  have hcol : ∀ b : β, (Finset.univ.filter (fun a => R a b)).card = 2 := by
    intro b
    have hle : (Finset.univ.filter (fun a => R a b)).card ≤ 3 := by
      have := Finset.card_le_univ (Finset.univ.filter (fun a => R a b))
      omega
    have hpos : 0 < (Finset.univ.filter (fun a => R a b)).card := Finset.card_pos.mpr (hR.2.1 b).1
    rcases (hR.2.1 b).2 with ⟨k, hk⟩
    omega
  refine ⟨hrow, hcol, ?_⟩
  intro T hT
  by_contra hgt
  have hle : T.card ≤ 3 := by
    have := Finset.card_le_univ T
    omega
  have htwo_or_three : T.card = 2 ∨ T.card = 3 := by omega
  rcases htwo_or_three with htwo | hthree
  · let rowSupp : α → Finset β := fun a => Finset.univ.filter (R a)
    have hinj : Function.Injective rowSupp := by
      intro a b hab
      by_contra hne
      have hcomm : Finset.univ.filter (fun y => R a y ∧ R b y) = rowSupp a := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowSupp]
        constructor
        · exact And.left
        · intro hay
          have hmem : y ∈ rowSupp b := by
            rw [← hab]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hay⟩
          exact ⟨hay, (Finset.mem_filter.mp hmem).2⟩
      have hodd := hR.2.2 a b hne
      rw [hcomm, hrow a] at hodd
      exact not_odd_of_even (by decide : Even 2) hodd
    have hsub : Finset.univ.image rowSupp ⊆ (Finset.univ : Finset β).powersetCard 2 := by
      intro S hS
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hrow a⟩
    have himg_card : (Finset.univ.image rowSupp).card = 3 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hα]
    have hpow_card : ((Finset.univ : Finset β).powersetCard 2).card = 3 := by
      rw [Finset.card_powersetCard, Finset.card_univ, hβ]
      decide
    have heq : Finset.univ.image rowSupp = (Finset.univ : Finset β).powersetCard 2 :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hT_mem : T ∈ Finset.univ.image rowSupp := by
      rw [heq]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, htwo⟩
    obtain ⟨a, _, haT⟩ := Finset.mem_image.mp hT_mem
    have hTa : T.filter (R a) = T := by
      ext y
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hyT
      rw [← haT] at hyT
      exact (Finset.mem_filter.mp hyT).2
    rcases hT a with hz | hodd
    · rw [hTa, htwo] at hz
      omega
    · rw [hTa, htwo] at hodd
      exact not_odd_of_even (by decide : Even 2) hodd
  · have hT_univ : T = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ T) (by rw [Finset.card_univ, hβ, hthree])
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    rcases hT a with hz | hodd
    · rw [hT_univ, hrow a] at hz
      omega
    · rw [hT_univ, hrow a] at hodd
      exact not_odd_of_even (by decide : Even 2) hodd

/-! ### Part B: Orthonormal bases of `Fin 5 → ZMod 2` obstruction (`31 < 35`) -/

/-- Hamming weight of a binary vector in `Fin k → ZMod 2`. -/
def hammingWeight {k : ℕ} (v : Fin k → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i => v i = 1)).card

/-- Number of common `1`-coordinates of two binary vectors in `Fin k → ZMod 2`. -/
def overlapCount {k : ℕ} (u v : Fin k → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i => u i = 1 ∧ v i = 1)).card

/-- A `5`-element orthonormal set in `Fin 5 → ZMod 2`: every vector has odd Hamming weight and
every pair of distinct vectors has even overlap. -/
def IsOrthonormalFive (A : Finset (Fin 5 → ZMod 2)) : Prop :=
  A.card = 5 ∧
  (∀ v ∈ A, Odd (hammingWeight v)) ∧
  (∀ u ∈ A, ∀ v ∈ A, u ≠ v → Even (overlapCount u v))

/-- Cross-compatibility of two binary vectors in `Fin 5 → ZMod 2`: their overlap is `0` or odd. -/
def AreCrossCompatible (u v : Fin 5 → ZMod 2) : Prop :=
  overlapCount u v = 0 ∨ Odd (overlapCount u v)

/-- The indicator vector in `Fin k → ZMod 2` supported on a subset `S`. -/
def vecOfFinset {k : ℕ} (S : Finset (Fin k)) : Fin k → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

/-- The support of a binary vector in `Fin k → ZMod 2`. -/
def vecSupport {k : ℕ} (v : Fin k → ZMod 2) : Finset (Fin k) :=
  Finset.univ.filter (fun i => v i = 1)

/-- The standard basis of `Fin 5 → ZMod 2` (five weight-`1` vectors). -/
def standardBasisFive : Finset (Fin 5 → ZMod 2) :=
  Finset.univ.image (fun i : Fin 5 => vecOfFinset ({i} : Finset (Fin 5)))

/-- The nonstandard orthonormal basis of `Fin 5 → ZMod 2` with unit pivot `pivot`: the unit vector
at `pivot` together with all four weight-`3` vectors supported outside `pivot`. -/
def nonstandardBasisFive (pivot : Fin 5) : Finset (Fin 5 → ZMod 2) :=
  insert (vecOfFinset ({pivot} : Finset (Fin 5)))
    (((Finset.univ.erase pivot).powersetCard 3).image vecOfFinset)

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  cases v with
  | zero => exact Or.inl rfl
  | succ v' =>
    cases v' with
    | zero => exact Or.inr rfl
    | succ _ =>
      exact (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) hv).elim

private lemma vecSupport_vecOfFinset {k : ℕ} (S : Finset (Fin k)) :
    vecSupport (vecOfFinset S) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [vecSupport, vecOfFinset, hi]

private lemma vecOfFinset_vecSupport {k : ℕ} (v : Fin k → ZMod 2) :
    vecOfFinset (vecSupport v) = v := by
  funext i
  simp only [vecOfFinset, vecSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases zmod_two_eq_zero_or_one (v i) with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma vecSupport_injective {k : ℕ} : Function.Injective (@vecSupport k) := by
  intro u v h
  rw [← vecOfFinset_vecSupport u, ← vecOfFinset_vecSupport v, h]

private lemma vecOfFinset_injective {k : ℕ} : Function.Injective (@vecOfFinset k) := by
  intro S T h
  have := congrArg vecSupport h
  rwa [vecSupport_vecOfFinset, vecSupport_vecOfFinset] at this

private lemma hammingWeight_eq_card_vecSupport {k : ℕ} (v : Fin k → ZMod 2) :
    hammingWeight v = (vecSupport v).card := rfl

private lemma hammingWeight_vecOfFinset {k : ℕ} (S : Finset (Fin k)) :
    hammingWeight (vecOfFinset S) = S.card := by
  rw [hammingWeight_eq_card_vecSupport, vecSupport_vecOfFinset]

private lemma overlapCount_eq_card_inter {k : ℕ} (u v : Fin k → ZMod 2) :
    overlapCount u v = (vecSupport u ∩ vecSupport v).card := by
  unfold overlapCount
  congr 1
  ext i
  simp [vecSupport]

private lemma hammingWeight_eq_zero_iff {k : ℕ} (v : Fin k → ZMod 2) :
    hammingWeight v = 0 ↔ v = 0 := by
  rw [hammingWeight_eq_card_vecSupport, Finset.card_eq_zero]
  constructor
  · intro h
    funext i
    rcases zmod_two_eq_zero_or_one (v i) with h0 | h1
    · exact h0
    · exfalso
      have : i ∈ vecSupport v := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
      rw [h] at this
      exact Finset.notMem_empty i this
  · rintro rfl
    ext i
    simp [vecSupport]

private lemma card_le_four_of_pairwise_intersecting_pairs (C : Finset (Finset (Fin 5)))
    (hcard : ∀ s ∈ C, s.card = 2)
    (hinter : ∀ s ∈ C, ∀ t ∈ C, (s ∩ t).Nonempty) :
    C.card ≤ 4 := by
  by_cases hne : C.Nonempty
  · obtain ⟨base, hbase⟩ := hne
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hcard base hbase)
    by_cases ha : ∀ s ∈ C, a ∈ s
    · have hsub : C ⊆ (Finset.univ.erase a).image (fun x => ({a, x} : Finset (Fin 5))) := by
        intro s hs
        have has : a ∈ s := ha s hs
        have herase : (s.erase a).card = 1 := by
          rw [Finset.card_erase_of_mem has, hcard s hs]
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp herase
        have hx_mem : x ∈ s.erase a := by rw [hx_eq]; exact Finset.mem_singleton_self x
        have hxa : x ≠ a := (Finset.mem_erase.mp hx_mem).1
        refine Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩, ?_⟩
        rw [← Finset.insert_erase has, hx_eq]
      calc C.card
          ≤ ((Finset.univ.erase a).image (fun x => ({a, x} : Finset (Fin 5)))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.erase a).card := Finset.card_image_le
        _ = 4 := by simp
    · by_cases hb : ∀ s ∈ C, b ∈ s
      · have hsub : C ⊆ (Finset.univ.erase b).image (fun x => ({b, x} : Finset (Fin 5))) := by
          intro s hs
          have hbs : b ∈ s := hb s hs
          have herase : (s.erase b).card = 1 := by
            rw [Finset.card_erase_of_mem hbs, hcard s hs]
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp herase
          have hx_mem : x ∈ s.erase b := by rw [hx_eq]; exact Finset.mem_singleton_self x
          have hxb : x ≠ b := (Finset.mem_erase.mp hx_mem).1
          refine Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxb, Finset.mem_univ x⟩, ?_⟩
          rw [← Finset.insert_erase hbs, hx_eq]
        calc C.card
            ≤ ((Finset.univ.erase b).image (fun x => ({b, x} : Finset (Fin 5)))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ.erase b).card := Finset.card_image_le
          _ = 4 := by simp
      · push Not at ha hb
        obtain ⟨sB, hsB_mem, ha_not_sB⟩ := ha
        obtain ⟨sA, hsA_mem, hb_not_sA⟩ := hb
        have hb_sB : b ∈ sB := by
          obtain ⟨x, hx⟩ := hinter sB hsB_mem {a, b} hbase
          rcases Finset.mem_inter.mp hx with ⟨hxsB, hxab⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
          rcases hxab with rfl | rfl
          · exact (ha_not_sB hxsB).elim
          · exact hxsB
        have ha_sA : a ∈ sA := by
          obtain ⟨x, hx⟩ := hinter sA hsA_mem {a, b} hbase
          rcases Finset.mem_inter.mp hx with ⟨hxsA, hxab⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
          rcases hxab with rfl | rfl
          · exact hxsA
          · exact (hb_not_sA hxsA).elim
        obtain ⟨c, hc_inter⟩ := hinter sB hsB_mem sA hsA_mem
        rcases Finset.mem_inter.mp hc_inter with ⟨hc_sB, hc_sA⟩
        have hca : c ≠ a := fun h => ha_not_sB (h ▸ hc_sB)
        have hcb : c ≠ b := fun h => hb_not_sA (h ▸ hc_sA)
        have hsB_eq : sB = {b, c} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hb_sB
            · exact hc_sB
          · rw [hcard sB hsB_mem, Finset.card_pair hcb.symm]
        have hsA_eq : sA = {a, c} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact ha_sA
            · exact hc_sA
          · rw [hcard sA hsA_mem, Finset.card_pair hca.symm]
        have hsub : C ⊆ ({a, b, c} : Finset (Fin 5)).powersetCard 2 := by
          intro s hs
          refine Finset.mem_powersetCard.mpr ⟨?_, hcard s hs⟩
          intro x hxs
          by_contra hx_not
          have hxa : x ≠ a := fun h => hx_not (by simp [h])
          have hxb : x ≠ b := fun h => hx_not (by simp [h])
          have hxc : x ≠ c := fun h => hx_not (by simp [h])
          obtain ⟨y, hy⟩ := hinter s hs {a, b} hbase
          rcases Finset.mem_inter.mp hy with ⟨hys, hyab⟩
          have hyx : y ≠ x := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hyab
            rcases hyab with rfl | rfl
            · exact hxa.symm
            · exact hxb.symm
          have hs_eq : s = {x, y} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hxs
              · exact hys
            · rw [hcard s hs, Finset.card_pair hyx.symm]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyab
          rcases hyab with rfl | rfl
          · obtain ⟨z, hz⟩ := hinter s hs sB hsB_mem
            rcases Finset.mem_inter.mp hz with ⟨hzs, hzsB⟩
            rw [hs_eq] at hzs
            rw [hsB_eq] at hzsB
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzs hzsB
            rcases hzs with rfl | rfl <;> rcases hzsB with rfl | rfl
            · exact hxb rfl
            · exact hxc rfl
            · exact hab rfl
            · exact hca rfl
          · obtain ⟨z, hz⟩ := hinter s hs sA hsA_mem
            rcases Finset.mem_inter.mp hz with ⟨hzs, hzsA⟩
            rw [hs_eq] at hzs
            rw [hsA_eq] at hzsA
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzs hzsA
            rcases hzs with rfl | rfl <;> rcases hzsA with rfl | rfl
            · exact hxa rfl
            · exact hxc rfl
            · exact hab rfl
            · exact hcb rfl
        have htri_card : ({a, b, c} : Finset (Fin 5)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
              Finset.card_pair hcb.symm]
        calc C.card
            ≤ (({a, b, c} : Finset (Fin 5)).powersetCard 2).card := Finset.card_le_card hsub
          _ = Nat.choose 3 2 := by rw [Finset.card_powersetCard, htri_card]
          _ ≤ 4 := by decide
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- Exact structural classification of `5`-element orthonormal subsets of `Fin 5 → ZMod 2`:
either the standard basis or one of the five nonstandard bases. -/
theorem orthonormalFive_classification {A : Finset (Fin 5 → ZMod 2)}
    (hA : IsOrthonormalFive A) :
    A = standardBasisFive ∨ ∃ pivot : Fin 5, A = nonstandardBasisFive pivot := by
  have hw_one_or_three : ∀ v ∈ A, hammingWeight v = 1 ∨ hammingWeight v = 3 := by
    intro v hv
    have hle : hammingWeight v ≤ 5 := by
      simpa [hammingWeight_eq_card_vecSupport] using Finset.card_le_univ (vecSupport v)
    rcases hA.2.1 v hv with ⟨k, hk⟩
    have hcases : hammingWeight v = 1 ∨ hammingWeight v = 3 ∨ hammingWeight v = 5 := by omega
    rcases hcases with h1 | h3 | h5
    · exact Or.inl h1
    · exact Or.inr h3
    · exfalso
      have hsupp : vecSupport v = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_univ, Fintype.card_fin, ← hammingWeight_eq_card_vecSupport, h5])
      have herase_pos : 0 < (A.erase v).card := by
        rw [Finset.card_erase_of_mem hv, hA.1]
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp herase_pos
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      have huA : u ∈ A := (Finset.mem_erase.mp hu).2
      have hover : overlapCount v u = hammingWeight u := by
        rw [overlapCount_eq_card_inter, hsupp, Finset.univ_inter, hammingWeight_eq_card_vecSupport]
      have heven := hA.2.2 v hv u huA huv.symm
      rw [hover] at heven
      exact not_odd_of_even heven (hA.2.1 u huA)
  let unitVecs := A.filter (fun v => hammingWeight v = 1)
  let tripleVecs := A.filter (fun v => hammingWeight v = 3)
  have hdisj : Disjoint unitVecs tripleVecs := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv1 hv3
    have h1 := (Finset.mem_filter.mp hv1).2
    have h3 := (Finset.mem_filter.mp hv3).2
    omega
  have hunion : unitVecs ∪ tripleVecs = A := by
    ext v
    simp only [unitVecs, tripleVecs, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases hw_one_or_three v hv with h1 | h3
      · exact Or.inl ⟨hv, h1⟩
      · exact Or.inr ⟨hv, h3⟩
  have hsum_card : unitVecs.card + tripleVecs.card = 5 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hA.1]
  have hunit_triple_disj : ∀ w ∈ unitVecs, ∀ v ∈ tripleVecs,
      Disjoint (vecSupport w) (vecSupport v) := by
    intro w hw v hv
    have hwA : w ∈ A := (Finset.mem_filter.mp hw).1
    have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
    have hw1 : hammingWeight w = 1 := (Finset.mem_filter.mp hw).2
    have hv3 : hammingWeight v = 3 := (Finset.mem_filter.mp hv).2
    have hne : w ≠ v := fun h => by rw [h] at hw1; omega
    have heven : Even (overlapCount w v) := hA.2.2 w hwA v hvA hne
    have hle : overlapCount w v ≤ 1 := by
      rw [overlapCount_eq_card_inter]
      calc (vecSupport w ∩ vecSupport v).card
          ≤ (vecSupport w).card := Finset.card_le_card Finset.inter_subset_left
        _ = 1 := hw1
    have hzero : (vecSupport w ∩ vecSupport v).card = 0 := by
      rw [← overlapCount_eq_card_inter]
      rcases heven with ⟨k, hk⟩
      omega
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hzero)
  let unitCoords : Finset (Fin 5) := unitVecs.biUnion vecSupport
  have hcoords_card : unitCoords.card = unitVecs.card := by
    rw [Finset.card_biUnion]
    · calc ∑ w ∈ unitVecs, (vecSupport w).card
          = ∑ _w ∈ unitVecs, 1 := Finset.sum_congr rfl (fun w hw => (Finset.mem_filter.mp hw).2)
        _ = unitVecs.card := by simp
    · intro u hu v hv huv
      have hu1 : (vecSupport u).card = 1 := (Finset.mem_filter.mp hu).2
      have hv1 : (vecSupport v).card = 1 := (Finset.mem_filter.mp hv).2
      obtain ⟨iu, hiu⟩ := Finset.card_eq_one.mp hu1
      obtain ⟨iv, hiv⟩ := Finset.card_eq_one.mp hv1
      show Disjoint (vecSupport u) (vecSupport v)
      rw [hiu, hiv, Finset.disjoint_singleton]
      intro heq
      apply huv
      apply vecSupport_injective
      rw [hiu, hiv, heq]
  have htriple_sub : ∀ v ∈ tripleVecs, vecSupport v ⊆ Finset.univ \ unitCoords := by
    intro v hv i hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, ?_⟩
    intro hic
    obtain ⟨w, hw, hiw⟩ := Finset.mem_biUnion.mp hic
    exact Finset.disjoint_left.mp (hunit_triple_disj w hw v hv) hiw hi
  have hunit_cases : unitVecs.card = 0 ∨ unitVecs.card = 1 ∨ unitVecs.card = 2 ∨
      unitVecs.card = 3 ∨ unitVecs.card = 4 ∨ unitVecs.card = 5 := by omega
  rcases hunit_cases with h0 | h1 | h2 | h3 | h4 | h5
  · exfalso
    have htr5 : tripleVecs.card = 5 := by omega
    let comps : Finset (Finset (Fin 5)) := tripleVecs.image (fun v => Finset.univ \ vecSupport v)
    have hcomp_inj : Set.InjOn (fun v : Fin 5 → ZMod 2 => Finset.univ \ vecSupport v)
        (tripleVecs : Set (Fin 5 → ZMod 2)) := by
      intro u _ v _ huv
      apply vecSupport_injective
      ext i
      have := Finset.ext_iff.mp huv i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
      tauto
    have hcomps_card : comps.card = 5 := by
      rw [Finset.card_image_of_injOn hcomp_inj, htr5]
    have hcomps_two : ∀ s ∈ comps, s.card = 2 := by
      intro s hs
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hv3 : (vecSupport v).card = 3 := (Finset.mem_filter.mp hv).2
      omega
    have hcomps_inter : ∀ s ∈ comps, ∀ t ∈ comps, (s ∩ t).Nonempty := by
      intro s hs t ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
      by_cases huv : u = v
      · subst huv
        rw [Finset.inter_self]
        refine Finset.card_pos.mp ?_
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hu3 : (vecSupport u).card = 3 := (Finset.mem_filter.mp hu).2
        omega
      · have hu3 : (vecSupport u).card = 3 := (Finset.mem_filter.mp hu).2
        have hv3 : (vecSupport v).card = 3 := (Finset.mem_filter.mp hv).2
        have heven : Even (vecSupport u ∩ vecSupport v).card := by
          rw [← overlapCount_eq_card_inter]
          exact hA.2.2 u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv
        have hlt3 : (vecSupport u ∩ vecSupport v).card < 3 := by
          by_contra hge
          have heq_l : vecSupport u ∩ vecSupport v = vecSupport u :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have heq_r : vecSupport u ∩ vecSupport v = vecSupport v :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact huv (vecSupport_injective (heq_l.symm.trans heq_r))
        have huni_le : (vecSupport u ∪ vecSupport v).card ≤ 5 := by
          simpa using Finset.card_le_univ (vecSupport u ∪ vecSupport v)
        have hinc := Finset.card_union_add_card_inter (vecSupport u) (vecSupport v)
        have hinter2 : (vecSupport u ∩ vecSupport v).card = 2 := by
          rcases heven with ⟨k, hk⟩
          omega
        have huni4 : (vecSupport u ∪ vecSupport v).card = 4 := by omega
        have hcomp_eq :
            (Finset.univ \ vecSupport u) ∩ (Finset.univ \ vecSupport v) =
            Finset.univ \ (vecSupport u ∪ vecSupport v) := by
          ext i
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_union]
          tauto
        rw [hcomp_eq]
        refine Finset.card_pos.mp ?_
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, huni4]
        omega
    have hle4 := card_le_four_of_pairwise_intersecting_pairs comps hcomps_two hcomps_inter
    omega
  · right
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
    have hw_mem : w ∈ unitVecs := by rw [hw_eq]; exact Finset.mem_singleton_self w
    have hw1 : (vecSupport w).card = 1 := (Finset.mem_filter.mp hw_mem).2
    obtain ⟨pivot, hpivot⟩ := Finset.card_eq_one.mp hw1
    have hw_vec : w = vecOfFinset ({pivot} : Finset (Fin 5)) := by
      rw [← vecOfFinset_vecSupport w, hpivot]
    have hcoords_eq : unitCoords = {pivot} := by
      simp [unitCoords, hw_eq, hpivot]
    have htr4 : tripleVecs.card = 4 := by omega
    have hsub_tr : tripleVecs ⊆ ((Finset.univ.erase pivot).powersetCard 3).image vecOfFinset := by
      intro v hv
      refine Finset.mem_image.mpr ⟨vecSupport v, ?_, vecOfFinset_vecSupport v⟩
      refine Finset.mem_powersetCard.mpr ⟨?_, (Finset.mem_filter.mp hv).2⟩
      have hsub := htriple_sub v hv
      rw [hcoords_eq] at hsub
      intro i hi
      have := Finset.mem_sdiff.mp (hsub hi)
      exact Finset.mem_erase.mpr ⟨by simpa using this.2, this.1⟩
    have hrhs_card : (((Finset.univ.erase pivot).powersetCard 3).image vecOfFinset).card = 4 := by
      rw [Finset.card_image_of_injective _ vecOfFinset_injective, Finset.card_powersetCard,
          Finset.card_erase_of_mem (Finset.mem_univ pivot), Finset.card_univ, Fintype.card_fin]
      decide
    have htr_eq : tripleVecs = ((Finset.univ.erase pivot).powersetCard 3).image vecOfFinset :=
      Finset.eq_of_subset_of_card_le hsub_tr (by omega)
    refine ⟨pivot, ?_⟩
    rw [← hunion, hw_eq, htr_eq, hw_vec]
    simp [nonstandardBasisFive]
  · exfalso
    have htr3 : tripleVecs.card = 3 := by omega
    have hrem : (Finset.univ \ unitCoords).card = 3 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          hcoords_card, h2]
    have hsub_single : tripleVecs ⊆ {vecOfFinset (Finset.univ \ unitCoords)} := by
      intro v hv
      rw [Finset.mem_singleton]
      have hv3 : (vecSupport v).card = 3 := (Finset.mem_filter.mp hv).2
      have hsupp_eq : vecSupport v = Finset.univ \ unitCoords :=
        Finset.eq_of_subset_of_card_le (htriple_sub v hv) (by omega)
      rw [← vecOfFinset_vecSupport v, hsupp_eq]
    have hle1 : tripleVecs.card ≤ 1 := by
      simpa using Finset.card_le_card hsub_single
    omega
  · exfalso
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < tripleVecs.card)
    have hle := Finset.card_le_card (htriple_sub v hv)
    have hrem : (Finset.univ \ unitCoords).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          hcoords_card, h3]
    have hv3 : (vecSupport v).card = 3 := (Finset.mem_filter.mp hv).2
    omega
  · exfalso
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < tripleVecs.card)
    have hle := Finset.card_le_card (htriple_sub v hv)
    have hrem : (Finset.univ \ unitCoords).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          hcoords_card, h4]
    have hv3 : (vecSupport v).card = 3 := (Finset.mem_filter.mp hv).2
    omega
  · left
    have hA_eq_unit : A = unitVecs := by
      have htr0 : tripleVecs = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [← hunion, htr0, Finset.union_empty]
    have hsub : unitVecs ⊆ standardBasisFive := by
      intro v hv
      have hv1 : (vecSupport v).card = 1 := (Finset.mem_filter.mp hv).2
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hv1
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      rw [← hi, vecOfFinset_vecSupport]
    have hstd_card : standardBasisFive.card = 5 := by
      rw [standardBasisFive, Finset.card_image_of_injective]
      · simp
      · intro i j hij
        have := vecOfFinset_injective hij
        simpa using this
    rw [hA_eq_unit]
    exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- The standard basis of `Fin 5 → ZMod 2` has total Hamming weight `5`. -/
theorem sum_hammingWeight_standardBasisFive :
    (∑ v ∈ standardBasisFive, hammingWeight v) = 5 := by
  have hcard : standardBasisFive.card = 5 := by
    rw [standardBasisFive, Finset.card_image_of_injective]
    · simp
    · intro i j hij
      simpa using vecOfFinset_injective hij
  calc ∑ v ∈ standardBasisFive, hammingWeight v
      = ∑ _v ∈ standardBasisFive, 1 := by
        refine Finset.sum_congr rfl ?_
        intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        rw [hammingWeight_vecOfFinset, Finset.card_singleton]
    _ = standardBasisFive.card := by simp
    _ = 5 := hcard

/-- Every nonstandard orthonormal basis of `Fin 5 → ZMod 2` has total Hamming weight `13`. -/
theorem sum_hammingWeight_nonstandardBasisFive (pivot : Fin 5) :
    (∑ v ∈ nonstandardBasisFive pivot, hammingWeight v) = 13 := by
  let triples := ((Finset.univ.erase pivot).powersetCard 3).image vecOfFinset
  have hnot : vecOfFinset ({pivot} : Finset (Fin 5)) ∉ triples := by
    intro hmem
    obtain ⟨S, hS, hEq⟩ := Finset.mem_image.mp hmem
    have hS3 : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
    have hSeq : S = {pivot} := vecOfFinset_injective hEq
    rw [hSeq, Finset.card_singleton] at hS3
    omega
  have htr_card : triples.card = 4 := by
    rw [Finset.card_image_of_injective _ vecOfFinset_injective, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ pivot), Finset.card_univ, Fintype.card_fin]
    decide
  rw [nonstandardBasisFive, Finset.sum_insert hnot, hammingWeight_vecOfFinset, Finset.card_singleton]
  have htr_sum : (∑ v ∈ triples, hammingWeight v) = 12 := by
    calc ∑ v ∈ triples, hammingWeight v
        = ∑ _v ∈ triples, 3 := by
          refine Finset.sum_congr rfl ?_
          intro v hv
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hv
          rw [hammingWeight_vecOfFinset, (Finset.mem_powersetCard.mp hS).2]
      _ = triples.card * 3 := by simp
      _ = 12 := by rw [htr_card]
  omega

/-- Every `5`-element orthonormal subset of `Fin 5 → ZMod 2` has total Hamming weight `5` or `13`. -/
theorem orthonormalFive_weight_sum {A : Finset (Fin 5 → ZMod 2)}
    (hA : IsOrthonormalFive A) :
    (∑ v ∈ A, hammingWeight v) = 5 ∨ (∑ v ∈ A, hammingWeight v) = 13 := by
  rcases orthonormalFive_classification hA with rfl | ⟨pivot, rfl⟩
  · exact Or.inl sum_hammingWeight_standardBasisFive
  · exact Or.inr (sum_hammingWeight_nonstandardBasisFive pivot)

/-- Two nonstandard orthonormal bases of `Fin 5 → ZMod 2` cannot be pairwise cross-compatible. -/
theorem not_crossCompatible_two_nonstandard {A B : Finset (Fin 5 → ZMod 2)}
    (hA : IsOrthonormalFive A) (hB : IsOrthonormalFive B)
    (hA_sum : (∑ v ∈ A, hammingWeight v) = 13)
    (hB_sum : (∑ v ∈ B, hammingWeight v) = 13) :
    ¬ (∀ u ∈ A, ∀ v ∈ B, AreCrossCompatible u v) := by
  intro hcompat
  have hA_nonstd : ∃ pA : Fin 5, A = nonstandardBasisFive pA := by
    rcases orthonormalFive_classification hA with rfl | h
    · rw [sum_hammingWeight_standardBasisFive] at hA_sum; omega
    · exact h
  have hB_nonstd : ∃ pB : Fin 5, B = nonstandardBasisFive pB := by
    rcases orthonormalFive_classification hB with rfl | h
    · rw [sum_hammingWeight_standardBasisFive] at hB_sum; omega
    · exact h
  obtain ⟨pA, rfl⟩ := hA_nonstd
  obtain ⟨pB, rfl⟩ := hB_nonstd
  by_cases hp : pA = pB
  · subst hp
    have hlt : ({pA} : Finset (Fin 5)).card < Fintype.card (Fin 5) := by simp
    obtain ⟨jA, hjA⟩ := exists_not_mem_of_card_lt hlt
    have hjA_ne : jA ≠ pA := by simpa using hjA
    have hlt_pair : ({pA, jA} : Finset (Fin 5)).card < Fintype.card (Fin 5) := by
      rw [Finset.card_pair hjA_ne.symm]; decide
    obtain ⟨jB, hjB⟩ := exists_not_mem_of_card_lt hlt_pair
    have hjB_ne_pA : jB ≠ pA := fun h => hjB (by simp [h])
    have hjB_ne_jA : jB ≠ jA := fun h => hjB (by simp [h])
    let SA : Finset (Fin 5) := (Finset.univ.erase pA).erase jA
    let SB : Finset (Fin 5) := (Finset.univ.erase pA).erase jB
    have hSA_card : SA.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjA_ne, Finset.mem_univ jA⟩),
          Finset.card_erase_of_mem (Finset.mem_univ pA), Finset.card_univ, Fintype.card_fin]
    have hSB_card : SB.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjB_ne_pA, Finset.mem_univ jB⟩),
          Finset.card_erase_of_mem (Finset.mem_univ pA), Finset.card_univ, Fintype.card_fin]
    have hu_mem : vecOfFinset SA ∈ nonstandardBasisFive pA := by
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨SA, ?_, rfl⟩)
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _, hSA_card⟩
    have hv_mem : vecOfFinset SB ∈ nonstandardBasisFive pA := by
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨SB, ?_, rfl⟩)
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _, hSB_card⟩
    have hinter : SA ∩ SB = Finset.univ \ {pA, jA, jB} := by
      ext x
      simp only [SA, SB, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_sdiff, true_and, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have htri : ({pA, jA, jB} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hjA_ne.symm, hjB_ne_pA.symm]),
          Finset.card_pair hjB_ne_jA.symm]
    have hover : overlapCount (vecOfFinset SA) (vecOfFinset SB) = 2 := by
      rw [overlapCount_eq_card_inter, vecSupport_vecOfFinset, vecSupport_vecOfFinset, hinter,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, htri]
    rcases hcompat _ hu_mem _ hv_mem with hz | hodd
    · omega
    · rw [hover] at hodd
      exact not_odd_of_even (by decide : Even 2) hodd
  · have hlt : ({pA, pB} : Finset (Fin 5)).card < Fintype.card (Fin 5) := by
      rw [Finset.card_pair hp]; decide
    obtain ⟨j, hj⟩ := exists_not_mem_of_card_lt hlt
    have hjA : j ≠ pA := fun h => hj (by simp [h])
    have hjB : j ≠ pB := fun h => hj (by simp [h])
    let SA : Finset (Fin 5) := (Finset.univ.erase pA).erase j
    let SB : Finset (Fin 5) := (Finset.univ.erase pB).erase j
    have hSA_card : SA.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjA, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ pA), Finset.card_univ, Fintype.card_fin]
    have hSB_card : SB.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjB, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ pB), Finset.card_univ, Fintype.card_fin]
    have hu_mem : vecOfFinset SA ∈ nonstandardBasisFive pA := by
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨SA, ?_, rfl⟩)
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _, hSA_card⟩
    have hv_mem : vecOfFinset SB ∈ nonstandardBasisFive pB := by
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨SB, ?_, rfl⟩)
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _, hSB_card⟩
    have hinter : SA ∩ SB = Finset.univ \ {pA, pB, j} := by
      ext x
      simp only [SA, SB, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_sdiff, true_and, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have htri : ({pA, pB, j} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hp, hjA.symm]),
          Finset.card_pair hjB.symm]
    have hover : overlapCount (vecOfFinset SA) (vecOfFinset SB) = 2 := by
      rw [overlapCount_eq_card_inter, vecSupport_vecOfFinset, vecSupport_vecOfFinset, hinter,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, htri]
    rcases hcompat _ hu_mem _ hv_mem with hz | hodd
    · omega
    · rw [hover] at hodd
      exact not_odd_of_even (by decide : Even 2) hodd

/-- Against a nonstandard orthonormal basis with pivot `pivot`, the unique weight-`4` vector
cross-compatible with the basis is the indicator of `univ.erase pivot`. -/
theorem nonstandardBasisFive_weight_four_unique {pivot : Fin 5} {w : Fin 5 → ZMod 2}
    (hw4 : hammingWeight w = 4)
    (hcompat : ∀ u ∈ nonstandardBasisFive pivot, AreCrossCompatible u w) :
    w = fun j => if j = pivot then 0 else 1 := by
  have hlt : (vecSupport w).card < Fintype.card (Fin 5) := by
    rw [← hammingWeight_eq_card_vecSupport, hw4]; decide
  obtain ⟨zeroCoord, hzeroCoord⟩ := exists_not_mem_of_card_lt hlt
  have hsupp_eq : vecSupport w = Finset.univ.erase zeroCoord := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
      rintro rfl
      exact hzeroCoord hx
    · rw [Finset.card_erase_of_mem (Finset.mem_univ zeroCoord), Finset.card_univ,
          Fintype.card_fin, ← hammingWeight_eq_card_vecSupport, hw4]
  have hzero_eq_pivot : zeroCoord = pivot := by
    by_contra hne
    have hlt_pair : ({pivot, zeroCoord} : Finset (Fin 5)).card < Fintype.card (Fin 5) := by
      rw [Finset.card_pair (Ne.symm hne)]; decide
    obtain ⟨drop, hdrop⟩ := exists_not_mem_of_card_lt hlt_pair
    have hdrop_p : drop ≠ pivot := fun h => hdrop (by simp [h])
    have hdrop_z : drop ≠ zeroCoord := fun h => hdrop (by simp [h])
    let S : Finset (Fin 5) := (Finset.univ.erase pivot).erase drop
    have hS_card : S.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hdrop_p, Finset.mem_univ drop⟩),
          Finset.card_erase_of_mem (Finset.mem_univ pivot), Finset.card_univ, Fintype.card_fin]
    have hu_mem : vecOfFinset S ∈ nonstandardBasisFive pivot := by
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨S, ?_, rfl⟩)
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _, hS_card⟩
    have hinter : S ∩ vecSupport w = Finset.univ \ {pivot, zeroCoord, drop} := by
      ext x
      rw [hsupp_eq]
      simp only [S, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_sdiff, true_and, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have htri : ({pivot, zeroCoord, drop} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hne, hdrop_p.symm]),
          Finset.card_pair hdrop_z.symm]
    have hover : overlapCount (vecOfFinset S) w = 2 := by
      rw [overlapCount_eq_card_inter, vecSupport_vecOfFinset, hinter,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, htri]
    rcases hcompat _ hu_mem with hz | hodd
    · omega
    · rw [hover] at hodd
      exact not_odd_of_even (by decide : Even 2) hodd
  subst hzero_eq_pivot
  funext j
  rw [← vecOfFinset_vecSupport w, hsupp_eq]
  simp only [vecOfFinset, Finset.mem_erase, Finset.mem_univ, and_true]
  by_cases hj : j = zeroCoord
  · simp [hj]
  · simp [hj]

/-- A nonstandard orthonormal basis of `Fin 5 → ZMod 2` (total weight `13`) admits a unique pivot
`pivot` and a unique weight-`4` nonzero even vector cross-compatible with it. -/
theorem f2_five_nonstandard_even_compatible_bound
    {A : Finset (Fin 5 → ZMod 2)} (hA : IsOrthonormalFive A)
    (hA_sum : (∑ v ∈ A, hammingWeight v) = 13) :
    ∃ pivot : Fin 5, A = nonstandardBasisFive pivot ∧
      ∀ w : Fin 5 → ZMod 2, Even (hammingWeight w) → w ≠ 0 →
        (∀ u ∈ A, AreCrossCompatible u w) →
        hammingWeight w = 4 → w = fun j => if j = pivot then 0 else 1 := by
  rcases orthonormalFive_classification hA with rfl | ⟨pivot, rfl⟩
  · rw [sum_hammingWeight_standardBasisFive] at hA_sum
    omega
  · refine ⟨pivot, rfl, ?_⟩
    intro w _ _ hcompat hw4
    exact nonstandardBasisFive_weight_four_unique hw4 hcompat

private lemma sum_even_weights_le_twelve {E : Finset (Fin 5 → ZMod 2)}
    (hE_card : E.card ≤ 3) (hE_even : ∀ w ∈ E, w ≠ 0 ∧ Even (hammingWeight w)) :
    (∑ w ∈ E, hammingWeight w) ≤ 12 := by
  calc ∑ w ∈ E, hammingWeight w
      ≤ ∑ _w ∈ E, 4 := by
        refine Finset.sum_le_sum ?_
        intro w hw
        have hle : hammingWeight w ≤ 5 := by
          simpa [hammingWeight_eq_card_vecSupport] using Finset.card_le_univ (vecSupport w)
        rcases (hE_even w hw).2 with ⟨k, hk⟩
        omega
    _ = E.card * 4 := by simp
    _ ≤ 12 := by omega

private lemma sum_even_weights_le_eight_of_nonstandard
    {A E : Finset (Fin 5 → ZMod 2)}
    (hA : IsOrthonormalFive A) (hA_sum : (∑ v ∈ A, hammingWeight v) = 13)
    (hE_card : E.card ≤ 3) (hE_even : ∀ w ∈ E, w ≠ 0 ∧ Even (hammingWeight w))
    (hEA : ∀ u ∈ A, ∀ w ∈ E, AreCrossCompatible u w) :
    (∑ w ∈ E, hammingWeight w) ≤ 8 := by
  obtain ⟨pivot, _, huniq⟩ := f2_five_nonstandard_even_compatible_bound hA hA_sum
  let wFour : Fin 5 → ZMod 2 := fun j => if j = pivot then 0 else 1
  let heavy := E.filter (fun w => hammingWeight w = 4)
  let light := E.filter (fun w => hammingWeight w ≠ 4)
  have hheavy_sub : heavy ⊆ {wFour} := by
    intro w hw
    rw [Finset.mem_singleton]
    have hwE : w ∈ E := (Finset.mem_filter.mp hw).1
    have hw4 : hammingWeight w = 4 := (Finset.mem_filter.mp hw).2
    exact huniq w (hE_even w hwE).2 (hE_even w hwE).1 (fun u hu => hEA u hu w hwE) hw4
  have hheavy_le : heavy.card ≤ 1 := by
    simpa using Finset.card_le_card hheavy_sub
  have hdisj : Disjoint heavy light := by
    refine Finset.disjoint_left.mpr ?_
    intro w hheavy hlight
    exact (Finset.mem_filter.mp hlight).2 (Finset.mem_filter.mp hheavy).2
  have hunion : heavy ∪ light = E := by
    ext w
    simp only [heavy, light, Finset.mem_union, Finset.mem_filter]
    tauto
  have hcard_split : heavy.card + light.card = E.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hheavy_sum : (∑ w ∈ heavy, hammingWeight w) = heavy.card * 4 := by
    calc ∑ w ∈ heavy, hammingWeight w
        = ∑ _w ∈ heavy, 4 := Finset.sum_congr rfl (fun w hw => (Finset.mem_filter.mp hw).2)
      _ = heavy.card * 4 := by simp
  have hlight_sum : (∑ w ∈ light, hammingWeight w) ≤ light.card * 2 := by
    calc ∑ w ∈ light, hammingWeight w
        ≤ ∑ _w ∈ light, 2 := by
          refine Finset.sum_le_sum ?_
          intro w hw
          have hwE : w ∈ E := (Finset.mem_filter.mp hw).1
          have hw_ne4 : hammingWeight w ≠ 4 := (Finset.mem_filter.mp hw).2
          have hle : hammingWeight w ≤ 5 := by
            simpa [hammingWeight_eq_card_vecSupport] using Finset.card_le_univ (vecSupport w)
          rcases (hE_even w hwE).2 with ⟨k, hk⟩
          omega
      _ = light.card * 2 := by simp
  have hsplit_sum :
      (∑ w ∈ E, hammingWeight w) =
      (∑ w ∈ heavy, hammingWeight w) + (∑ w ∈ light, hammingWeight w) := by
    rw [← hunion, Finset.sum_union hdisj]
  omega

/-- Three pairwise cross-compatible orthonormal bases of `Fin 5 → ZMod 2` together with at most `3`
nonzero even vectors cross-compatible with all three have total Hamming weight at most `31`. -/
theorem f2_five_orthonormal_edge_sum_le_thirty_one
    {A B C E : Finset (Fin 5 → ZMod 2)}
    (hA : IsOrthonormalFive A) (hB : IsOrthonormalFive B) (hC : IsOrthonormalFive C)
    (hAB : ∀ u ∈ A, ∀ v ∈ B, AreCrossCompatible u v)
    (hAC : ∀ u ∈ A, ∀ v ∈ C, AreCrossCompatible u v)
    (hBC : ∀ u ∈ B, ∀ v ∈ C, AreCrossCompatible u v)
    (hE_card : E.card ≤ 3)
    (hE_even : ∀ w ∈ E, w ≠ 0 ∧ Even (hammingWeight w))
    (hEA : ∀ u ∈ A, ∀ w ∈ E, AreCrossCompatible u w)
    (hEB : ∀ u ∈ B, ∀ w ∈ E, AreCrossCompatible u w)
    (hEC : ∀ u ∈ C, ∀ w ∈ E, AreCrossCompatible u w) :
    (∑ v ∈ A, hammingWeight v) + (∑ v ∈ B, hammingWeight v) +
    (∑ v ∈ C, hammingWeight v) + (∑ w ∈ E, hammingWeight w) ≤ 31 := by
  rcases orthonormalFive_weight_sum hA with hsA | hsA <;>
  rcases orthonormalFive_weight_sum hB with hsB | hsB <;>
  rcases orthonormalFive_weight_sum hC with hsC | hsC
  · have hE := sum_even_weights_le_twelve hE_card hE_even
    omega
  · have hE := sum_even_weights_le_eight_of_nonstandard hC hsC hE_card hE_even hEC
    omega
  · have hE := sum_even_weights_le_eight_of_nonstandard hB hsB hE_card hE_even hEB
    omega
  · exact (not_crossCompatible_two_nonstandard hB hC hsB hsC hBC).elim
  · have hE := sum_even_weights_le_eight_of_nonstandard hA hsA hE_card hE_even hEA
    omega
  · exact (not_crossCompatible_two_nonstandard hA hC hsA hsC hAC).elim
  · exact (not_crossCompatible_two_nonstandard hA hB hsA hsB hAB).elim
  · exact (not_crossCompatible_two_nonstandard hA hB hsA hsB hAB).elim

/-! ### Part C: Bowtie `|W_3| ≤ 4` and Disjoint-Triangles Obstructions -/

private lemma card_inter_three_subsets_fin_four {S T : Finset (Fin 4)}
    (hS : S.card = 3) (hT : T.card = 3) :
    (S = T ∧ (S ∩ T).card = 3) ∨ (S ≠ T ∧ (S ∩ T).card = 2) := by
  by_cases h : S = T
  · left
    exact ⟨h, by rw [h, Finset.inter_self, hT]⟩
  · right
    refine ⟨h, ?_⟩
    have hlt : (S ∩ T).card < 3 := by
      by_contra hge
      have hL : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hR : S ∩ T = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact h (hL.symm.trans hR)
    have huni : (S ∪ T).card ≤ 4 := by
      simpa using Finset.card_le_univ (S ∪ T)
    have hinc := Finset.card_union_add_card_inter S T
    omega

/-- Bound and rigidity for compatible triple-leaf signatures on a `5`-vertex bowtie: there are at
most `4` such pairs, none has a full `3`-element signature, and equality (`4`) forces all four to
share a single `1`-element signature and cover all four `3`-subsets of the `4` leaves. -/
theorem bowtie_triple_subset_card_le_four
    (triples : Finset (Finset (Fin 4) × Finset (Fin 3)))
    (hshape : ∀ p ∈ triples, p.1.card = 3 ∧ Odd p.2.card)
    (hpair : ∀ p ∈ triples, ∀ q ∈ triples, p ≠ q →
      (p.1 ∩ q.1).card + (p.2 ∩ q.2).card = 0 ∨
      Odd ((p.1 ∩ q.1).card + (p.2 ∩ q.2).card))
    (hleaf : ∀ ℓ : Fin 4, (triples.filter (fun p => ℓ ∈ p.1)).card < 5 →
      ∃ s : Finset (Fin 3), Odd s.card ∧ ∀ p ∈ triples,
        ((if ℓ ∈ p.1 then 1 else 0) + (s ∩ p.2).card) = 0 ∨
        Odd ((if ℓ ∈ p.1 then 1 else 0) + (s ∩ p.2).card)) :
    triples.card ≤ 4 ∧
    (∀ p ∈ triples, p.2.card = 1) ∧
    (triples.card = 4 →
      ∃ s : Finset (Fin 3), s.card = 1 ∧ (∀ p ∈ triples, p.2 = s) ∧
        triples.image Prod.fst = (Finset.univ : Finset (Fin 4)).powersetCard 3) := by
  have hsig_one_or_three : ∀ p ∈ triples, p.2.card = 1 ∨ p.2.card = 3 := by
    intro p hp
    have hle : p.2.card ≤ 3 := by simpa using Finset.card_le_univ p.2
    rcases (hshape p hp).2 with ⟨k, hk⟩
    omega
  have hpair_odd : ∀ p ∈ triples, ∀ q ∈ triples, p ≠ q →
      Odd ((p.1 ∩ q.1).card + (p.2 ∩ q.2).card) := by
    intro p hp q hq hne
    have hge : 2 ≤ (p.1 ∩ q.1).card := by
      rcases card_inter_three_subsets_fin_four (hshape p hp).1 (hshape q hq).1 with
        ⟨_, h3⟩ | ⟨_, h2⟩ <;> omega
    rcases hpair p hp q hq hne with hz | hodd
    · omega
    · exact hodd
  have hfull_eq_univ : ∀ s : Finset (Fin 3), s.card = 3 → s = Finset.univ := by
    intro s hs
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ s)
      (by rw [Finset.card_univ, Fintype.card_fin, hs])
  have hfull_inter_two : ∀ u ∈ triples, u.2.card = 3 → ∀ p ∈ triples, p ≠ u →
      p.1 ≠ u.1 ∧ (p.1 ∩ u.1).card = 2 := by
    intro u hu hu3 p hp hpu
    have huniv : u.2 = Finset.univ := hfull_eq_univ u.2 hu3
    have hodd_sum := hpair_odd p hp u hu hpu
    rw [huniv, Finset.inter_univ] at hodd_sum
    rcases (hshape p hp).2 with ⟨a, ha⟩
    rcases hodd_sum with ⟨b, hb⟩
    rcases card_inter_three_subsets_fin_four (hshape p hp).1 (hshape u hu).1 with
      ⟨_, h3⟩ | ⟨hne, h2⟩
    · omega
    · exact ⟨hne, h2⟩
  let fullSigs := triples.filter (fun p => p.2.card = 3)
  let singleSigs := triples.filter (fun p => p.2.card = 1)
  have hdisj_fs : Disjoint fullSigs singleSigs := by
    refine Finset.disjoint_left.mpr ?_
    intro p hfull hsingle
    have := (Finset.mem_filter.mp hfull).2
    have := (Finset.mem_filter.mp hsingle).2
    omega
  have hunion_fs : fullSigs ∪ singleSigs = triples := by
    ext p
    simp only [fullSigs, singleSigs, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases hsig_one_or_three p hp with h1 | h3
      · exact Or.inr ⟨hp, h1⟩
      · exact Or.inl ⟨hp, h3⟩
  have hsingle_rel : ∀ p ∈ singleSigs, ∀ q ∈ singleSigs, p ≠ q →
      (p.1 ≠ q.1 → p.2 = q.2) ∧ (p.2 ≠ q.2 → p.1 = q.1) := by
    intro p hp q hq hpq
    have hpT : p ∈ triples := (Finset.mem_filter.mp hp).1
    have hqT : q ∈ triples := (Finset.mem_filter.mp hq).1
    have hp1 : p.2.card = 1 := (Finset.mem_filter.mp hp).2
    have hq1 : q.2.card = 1 := (Finset.mem_filter.mp hq).2
    have hodd := hpair_odd p hpT q hqT hpq
    obtain ⟨xp, hxp⟩ := Finset.card_eq_one.mp hp1
    obtain ⟨xq, hxq⟩ := Finset.card_eq_one.mp hq1
    have hinter_sig : (p.2 = q.2 ∧ (p.2 ∩ q.2).card = 1) ∨
        (p.2 ≠ q.2 ∧ (p.2 ∩ q.2).card = 0) := by
      by_cases heq : p.2 = q.2
      · left; exact ⟨heq, by rw [heq, Finset.inter_self, hq1]⟩
      · right
        refine ⟨heq, ?_⟩
        have hxne : xp ≠ xq := fun h => heq (by rw [hxp, hxq, h])
        rw [hxp, hxq]
        simp [hxne]
    rcases card_inter_three_subsets_fin_four (hshape p hpT).1 (hshape q hqT).1 with
      ⟨heq_fst, hcard_fst⟩ | ⟨hne_fst, hcard_fst⟩ <;>
    rcases hinter_sig with ⟨heq_snd, hcard_snd⟩ | ⟨hne_snd, hcard_snd⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
    · exact ⟨fun h => (h heq_fst).elim, fun _ => heq_fst⟩
    · exact ⟨fun _ => heq_snd, fun h => (h heq_snd).elim⟩
    · exfalso; rcases hodd with ⟨k, hk⟩; omega
  have hsingle_struct :
      (singleSigs.card ≤ 3 ∧ ∀ p ∈ singleSigs, ∀ q ∈ singleSigs, p.1 = q.1) ∨
      (∃ s : Finset (Fin 3), s.card = 1 ∧ (∀ p ∈ singleSigs, p.2 = s) ∧
        Set.InjOn Prod.fst (singleSigs : Set (Finset (Fin 4) × Finset (Fin 3)))) := by
    by_cases hsame : ∀ p ∈ singleSigs, ∀ q ∈ singleSigs, p.1 = q.1
    · left
      refine ⟨?_, hsame⟩
      have hinj_snd : Set.InjOn Prod.snd (singleSigs : Set (Finset (Fin 4) × Finset (Fin 3))) := by
        intro p hp q hq hsnd
        exact Prod.ext (hsame p hp q hq) hsnd
      have hsub : singleSigs.image Prod.snd ⊆ (Finset.univ : Finset (Fin 3)).powersetCard 1 := by
        intro s hs
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hp).2⟩
      calc singleSigs.card
          = (singleSigs.image Prod.snd).card := (Finset.card_image_of_injOn hinj_snd).symm
        _ ≤ ((Finset.univ : Finset (Fin 3)).powersetCard 1).card := Finset.card_le_card hsub
        _ = 3 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
    · right
      push Not at hsame
      obtain ⟨p, hp, q, hq, hpq_fst⟩ := hsame
      have hpq : p ≠ q := fun h => hpq_fst (congrArg Prod.fst h)
      have hpq_snd : p.2 = q.2 := (hsingle_rel p hp q hq hpq).1 hpq_fst
      have hall_snd : ∀ r ∈ singleSigs, r.2 = p.2 := by
        intro r hr
        by_cases hrp : r.1 = p.1
        · have hrq_fst : r.1 ≠ q.1 := by rwa [hrp]
          have hrq : r ≠ q := fun h => hrq_fst (congrArg Prod.fst h)
          exact ((hsingle_rel r hr q hq hrq).1 hrq_fst).trans hpq_snd.symm
        · have hrp_ne : r ≠ p := fun h => hrp (congrArg Prod.fst h)
          exact (hsingle_rel r hr p hp hrp_ne).1 hrp
      refine ⟨p.2, (Finset.mem_filter.mp hp).2, hall_snd, ?_⟩
      intro r hr t ht hfst
      exact Prod.ext hfst ((hall_snd r hr).trans (hall_snd t ht).symm)
  have hfull_inj : Set.InjOn Prod.fst (fullSigs : Set (Finset (Fin 4) × Finset (Fin 3))) := by
    intro u hu v hv hfst
    by_contra huv
    exact (hfull_inter_two u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
      v (Finset.mem_filter.mp hv).1 (Ne.symm huv)).1 hfst.symm
  have hdisj_fst : Disjoint (fullSigs.image Prod.fst) (singleSigs.image Prod.fst) := by
    refine Finset.disjoint_left.mpr ?_
    intro S hSf hSs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hSf
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hSs
    have hpu : p ≠ u := by
      intro h
      have h1 := (Finset.mem_filter.mp hp).2
      have h3 := (Finset.mem_filter.mp hu).2
      rw [h] at h1
      omega
    exact (hfull_inter_two u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
      p (Finset.mem_filter.mp hp).1 hpu).1 hpeq
  have hpow4_card : ((Finset.univ : Finset (Fin 4)).powersetCard 3).card = 4 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hfst_sub : ∀ sub ⊆ triples,
      sub.image Prod.fst ⊆ (Finset.univ : Finset (Fin 4)).powersetCard 3 := by
    intro sub hsub S hS
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hshape p (hsub hp)).1⟩
  have hcard_le_six : triples.card ≤ 6 := by
    have hsplit : fullSigs.card + singleSigs.card = triples.card := by
      rw [← Finset.card_union_of_disjoint hdisj_fs, hunion_fs]
    have hunion_sub : fullSigs.image Prod.fst ∪ singleSigs.image Prod.fst ⊆
        (Finset.univ : Finset (Fin 4)).powersetCard 3 :=
      Finset.union_subset (hfst_sub fullSigs (Finset.filter_subset _ _))
        (hfst_sub singleSigs (Finset.filter_subset _ _))
    have hfst_sum : (fullSigs.image Prod.fst).card + (singleSigs.image Prod.fst).card ≤ 4 := by
      rw [← Finset.card_union_of_disjoint hdisj_fst]
      have := Finset.card_le_card hunion_sub
      omega
    have hfull_eq_fst : fullSigs.card = (fullSigs.image Prod.fst).card :=
      (Finset.card_image_of_injOn hfull_inj).symm
    rcases hsingle_struct with ⟨hs_le3, _⟩ | ⟨_, _, _, hinj_s⟩
    · by_cases hs_ne : singleSigs.Nonempty
      · have hs_img_pos : 1 ≤ (singleSigs.image Prod.fst).card :=
          Finset.card_pos.mpr (hs_ne.image Prod.fst)
        omega
      · have hs0 : singleSigs.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hs_ne)
        omega
    · have hs_eq_fst : singleSigs.card = (singleSigs.image Prod.fst).card :=
        (Finset.card_image_of_injOn hinj_s).symm
      omega
  have hfull_empty : fullSigs = ∅ := by
    by_contra hne
    obtain ⟨u, hu_full⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have huT : u ∈ triples := (Finset.mem_filter.mp hu_full).1
    have hu3 : u.2.card = 3 := (Finset.mem_filter.mp hu_full).2
    have hu_univ : u.2 = Finset.univ := hfull_eq_univ u.2 hu3
    have hdeg_ge_five : ∀ ℓ ∈ u.1, 5 ≤ (triples.filter (fun p => ℓ ∈ p.1)).card := by
      intro ℓ hℓ
      by_contra hlt
      push Not at hlt
      obtain ⟨s, hs_odd, hcompat⟩ := hleaf ℓ hlt
      rcases hcompat u huT with hz | hodd
      · simp [hℓ, hu_univ] at hz
      · simp only [hℓ, ↓reduceIte, hu_univ, Finset.inter_univ] at hodd
        rcases hs_odd with ⟨a, ha⟩
        rcases hodd with ⟨b, hb⟩
        omega
    have hdouble_lhs : 15 ≤ ∑ ℓ ∈ u.1, (triples.filter (fun p => ℓ ∈ p.1)).card := by
      calc 15 = u.1.card * 5 := by rw [(hshape u huT).1]
        _ = ∑ _ℓ ∈ u.1, 5 := by simp
        _ ≤ ∑ ℓ ∈ u.1, (triples.filter (fun p => ℓ ∈ p.1)).card :=
            Finset.sum_le_sum (fun ℓ hℓ => hdeg_ge_five ℓ hℓ)
    have hdouble_eq :
        (∑ ℓ ∈ u.1, (triples.filter (fun p => ℓ ∈ p.1)).card) =
        ∑ p ∈ triples, (p.1 ∩ u.1).card := by
      calc ∑ ℓ ∈ u.1, (triples.filter (fun p => ℓ ∈ p.1)).card
          = ∑ ℓ ∈ u.1, ∑ p ∈ triples, (if ℓ ∈ p.1 then 1 else 0) := by
            refine Finset.sum_congr rfl ?_
            intro ℓ _
            rw [Finset.card_filter]
        _ = ∑ p ∈ triples, ∑ ℓ ∈ u.1, (if ℓ ∈ p.1 then 1 else 0) := Finset.sum_comm
        _ = ∑ p ∈ triples, (p.1 ∩ u.1).card := by
            refine Finset.sum_congr rfl ?_
            intro p _
            rw [← Finset.card_filter]
            congr 1
            ext ℓ
            simp [and_comm]
    have hdouble_rhs :
        (∑ p ∈ triples, (p.1 ∩ u.1).card) = 3 + 2 * (triples.card - 1) := by
      rw [← Finset.add_sum_erase _ _ huT, Finset.inter_self, (hshape u huT).1]
      have herase_sum : (∑ p ∈ triples.erase u, (p.1 ∩ u.1).card) = 2 * (triples.card - 1) := by
        calc ∑ p ∈ triples.erase u, (p.1 ∩ u.1).card
            = ∑ _p ∈ triples.erase u, 2 := by
              refine Finset.sum_congr rfl ?_
              intro p hp
              exact (hfull_inter_two u huT hu3 p (Finset.mem_erase.mp hp).2
                (Finset.mem_erase.mp hp).1).2
          _ = (triples.erase u).card * 2 := by simp
          _ = 2 * (triples.card - 1) := by rw [Finset.card_erase_of_mem huT]; omega
      omega
    omega
  have hall_single : triples = singleSigs := by
    rw [← hunion_fs, hfull_empty, Finset.empty_union]
  have hall_one : ∀ p ∈ triples, p.2.card = 1 := by
    intro p hp
    rw [hall_single] at hp
    exact (Finset.mem_filter.mp hp).2
  rcases hsingle_struct with ⟨hs_le3, _⟩ | ⟨s, hs1, hs_all, hinj_s⟩
  · rw [← hall_single] at hs_le3
    refine ⟨by omega, hall_one, fun h4 => by omega⟩
  · have hcard_eq_img : triples.card = (triples.image Prod.fst).card := by
      rw [hall_single, Finset.card_image_of_injOn hinj_s]
    have hle4 : triples.card ≤ 4 := by
      rw [hcard_eq_img]
      have := Finset.card_le_card (hfst_sub triples (Finset.Subset.refl _))
      omega
    refine ⟨hle4, hall_one, ?_⟩
    intro h4
    refine ⟨s, hs1, fun p hp => hs_all p (hall_single ▸ hp), ?_⟩
    exact Finset.eq_of_subset_of_card_le (hfst_sub triples (Finset.Subset.refl _)) (by omega)

/-- If the vertex set of a simple graph is covered by an independent set `P`, a non-edge `{a, b}`,
and one apex vertex `c`, then every triangle contains `c`, so no two triangles are disjoint. -/
theorem no_two_disjoint_triangles_of_independent_and_nonedge
    {α : Type*} [DecidableEq α]
    (H : SimpleGraph α) (P : Finset α) (a b c : α)
    (hcover : ∀ x : α, x ∈ P ∨ x = a ∨ x = b ∨ x = c)
    (hP : ∀ u ∈ P, ∀ v ∈ P, ¬ H.Adj u v)
    (hab : ¬ H.Adj a b)
    (leftTri rightTri : Finset α) (hdisj : Disjoint leftTri rightTri)
    (hcardL : leftTri.card = 3) (hcardR : rightTri.card = 3)
    (htriL : ∀ u ∈ leftTri, ∀ v ∈ leftTri, u ≠ v → H.Adj u v)
    (htriR : ∀ u ∈ rightTri, ∀ v ∈ rightTri, u ≠ v → H.Adj u v) :
    False := by
  have hmem_c : ∀ L : Finset α, L.card = 3 → (∀ u ∈ L, ∀ v ∈ L, u ≠ v → H.Adj u v) → c ∈ L := by
    intro L hcard htri
    by_contra hcL
    have hsub : L ⊆ (L ∩ P) ∪ (L ∩ {a, b}) := by
      intro x hx
      rcases hcover x with hxP | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
      · exact (hcL hx).elim
    have hLP : (L ∩ P).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro u hu v hv
      by_contra huv
      exact hP u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2
        (htri u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 huv)
    have hLab : (L ∩ {a, b}).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro u hu v hv
      by_contra huv
      have hadj : H.Adj u v :=
        htri u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 huv
      have huab := (Finset.mem_inter.mp hu).2
      have hvab := (Finset.mem_inter.mp hv).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at huab hvab
      rcases huab with rfl | rfl <;> rcases hvab with rfl | rfl
      · exact huv rfl
      · exact hab hadj
      · exact hab (by simpa [H.adj_comm] using hadj)
      · exact huv rfl
    have hle2 : L.card ≤ 2 := by
      calc L.card
          ≤ ((L ∩ P) ∪ (L ∩ {a, b})).card := Finset.card_le_card hsub
        _ ≤ (L ∩ P).card + (L ∩ {a, b}).card := Finset.card_union_le _ _
        _ ≤ 2 := by omega
    omega
  exact Finset.disjoint_left.mp hdisj (hmem_c leftTri hcardL htriL) (hmem_c rightTri hcardR htriR)

end FlatCoEulerianGraphs
