module

public import FlatCoEulerianGraphs.Defs
public import FlatCoEulerianGraphs.Structure
public import FlatCoEulerianGraphs.LocalModels
public import FlatCoEulerianGraphs.BipartiteBlocks
public import FlatCoEulerianGraphs.RankBounds

/-!
# Elimination of Eight-Regular Odd-Order Flat Co-Eulerian Graphs Below Order 29

This module proves that no connected `8`-regular flat co-Eulerian graph of odd order `3 ≤ |V| < 29`
exists (advancing Conjecture 4.7 of Shahn Majid, *Quantum Riemannian geometries on graphs over
`𝔽₂`*, `arXiv:2611.39915v1`).

Under `|V| ≤ 27` and degree `8`, the rank-nullity bound forces the canonical local block count at
every vertex `x` to be either `6` or `4`:
* Six blocks (`degreeEight_not_six_localBlocks`): the block sizes are `{3, 1, 1, 1, 1, 1}`,
  producing three cross-compatible orthonormal bases and at most three nonzero even vectors in
  `𝔽₂⁵` whose total Hamming weight is at most `31` by `f2_five_orthonormal_edge_sum_le_thirty_one`,
  contradicting the double count `5 * 7 = 35`.
* Four blocks of sizes `{3, 3, 1, 1}` (`degreeEight_not_three_three_one_one`): injectivity into the
  `3 × 3` product of the two triple blocks bounds shared-block distance-two vertices by `9`, forcing
  `|distTwo G x| ≥ 21` and `|V| ≥ 30 > 27`.
* Four blocks of sizes `{5, 1, 1, 1}` (`degreeEight_not_five_one_one_one`): whether the `5`-block is
  `K_5` or a bowtie (bounded via `bowtie_triple_subset_card_le_four`), no distance-two vertex touches
  all four blocks, forcing `|V| = 27` and two disjoint triangles in the auxiliary codegree-two graph
  on `N(x)`, contradicting `no_two_disjoint_triangles_of_independent_and_nonedge`.
-/

set_option autoImplicit false

@[expose] public section

namespace FlatCoEulerianGraphs

open SimpleGraph

section DistanceTwoAccounting

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma not_odd_of_even_nat {n : ℕ} (he : Even n) (ho : Odd n) : False := by
  rcases he with ⟨a, ha⟩
  rcases ho with ⟨b, hb⟩
  omega

private lemma card_univ_filter_coe {α : Type*} [DecidableEq α]
    (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun x : S => p x.1)).card = (S.filter p).card := by
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvS, hpv⟩
    exact ⟨⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv⟩, rfl⟩

private lemma card_eq_three_decomp {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 3) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {a, b, c} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have herase : (S.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha, h]
  obtain ⟨b, c, hbc, hpair⟩ := Finset.card_eq_two.mp herase
  have hb_er : b ∈ S.erase a := by rw [hpair]; simp
  have hc_er : c ∈ S.erase a := by rw [hpair]; simp
  have hab : a ≠ b := (Finset.mem_erase.mp hb_er).1.symm
  have hac : a ≠ c := (Finset.mem_erase.mp hc_er).1.symm
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  rw [← Finset.insert_erase ha, hpair]

private lemma card_distTwo_add_deg_add_one_le {G : SimpleGraph V} [DecidableRel G.Adj] (x : V) :
    1 + (G.neighborFinset x).card + (distTwo G x).card ≤ Fintype.card V := by
  have hx_not : x ∉ G.neighborFinset x ∪ distTwo G x := by
    simp [distTwo]
  have hdisj : Disjoint (G.neighborFinset x) (distTwo G x) := by
    refine Finset.disjoint_left.mpr fun w hw_nbr hw_dist => ?_
    exact (Finset.mem_filter.mp hw_dist).2.2.1 ((SimpleGraph.mem_neighborFinset G x w).mp hw_nbr)
  have hle := Finset.card_le_univ (insert x (G.neighborFinset x ∪ distTwo G x))
  rw [Finset.card_insert_of_notMem hx_not, Finset.card_union_of_disjoint hdisj] at hle
  omega

private lemma card_distTwo_add_deg_add_one_eq {G : SimpleGraph V} [DecidableRel G.Adj] {x : V}
    (hall : ∀ w : V, w ≠ x → ¬ G.Adj x w → w ∈ distTwo G x) :
    1 + (G.neighborFinset x).card + (distTwo G x).card = Fintype.card V := by
  have hx_not : x ∉ G.neighborFinset x ∪ distTwo G x := by
    simp [distTwo]
  have hdisj : Disjoint (G.neighborFinset x) (distTwo G x) := by
    refine Finset.disjoint_left.mpr fun w hw_nbr hw_dist => ?_
    exact (Finset.mem_filter.mp hw_dist).2.2.1 ((SimpleGraph.mem_neighborFinset G x w).mp hw_nbr)
  have huniv : insert x (G.neighborFinset x ∪ distTwo G x) = Finset.univ := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_univ,
      iff_true]
    by_cases hwx : w = x
    · exact Or.inl hwx
    · by_cases hxw : G.Adj x w
      · exact Or.inr (Or.inl hxw)
      · exact Or.inr (Or.inr (hall w hwx hxw))
  have hcard := congr_arg Finset.card huniv
  rw [Finset.card_insert_of_notMem hx_not, Finset.card_union_of_disjoint hdisj,
    Finset.card_univ] at hcard
  omega

private lemma mem_distTwo_of_card_eq {G : SimpleGraph V} [DecidableRel G.Adj] {x : V}
    (hcard : 1 + (G.neighborFinset x).card + (distTwo G x).card = Fintype.card V) :
    ∀ w : V, w ≠ x → ¬ G.Adj x w → w ∈ distTwo G x := by
  have hx_not : x ∉ G.neighborFinset x ∪ distTwo G x := by
    simp [distTwo]
  have hdisj : Disjoint (G.neighborFinset x) (distTwo G x) := by
    refine Finset.disjoint_left.mpr fun w hw_nbr hw_dist => ?_
    exact (Finset.mem_filter.mp hw_dist).2.2.1 ((SimpleGraph.mem_neighborFinset G x w).mp hw_nbr)
  have huniv : insert x (G.neighborFinset x ∪ distTwo G x) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_union_of_disjoint hdisj, Finset.card_univ]
    omega
  intro w hwx hxw
  have hw_mem : w ∈ insert x (G.neighborFinset x ∪ distTwo G x) := by
    rw [huniv]
    exact Finset.mem_univ w
  simp only [Finset.mem_insert, Finset.mem_union, SimpleGraph.mem_neighborFinset] at hw_mem
  rcases hw_mem with rfl | hadj | hdist
  · exact (hwx rfl).elim
  · exact (hxw hadj).elim
  · exact hdist

private lemma neighborFinset_card_split {G : SimpleGraph V} [DecidableRel G.Adj] {x u : V}
    (hu : u ∈ G.neighborFinset x) :
    (G.neighborFinset u).card =
      1 + ((G.neighborFinset x).filter (G.Adj u)).card + ((distTwo G x).filter (G.Adj u)).card := by
  have hxu : G.Adj x u := (SimpleGraph.mem_neighborFinset G x u).mp hu
  have heq :
      G.neighborFinset u =
        insert x (((G.neighborFinset x).filter (G.Adj u)) ∪ ((distTwo G x).filter (G.Adj u))) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_union,
      Finset.mem_filter]
    constructor
    · intro huw
      by_cases hwx : w = x
      · exact Or.inl hwx
      · by_cases hxw : G.Adj x w
        · exact Or.inr (Or.inl ⟨hxw, huw⟩)
        · refine Or.inr (Or.inr ⟨?_, huw⟩)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ w, hwx, hxw, ⟨u, mem_commonNeighbors.mpr ⟨hxu, huw.symm⟩⟩⟩
    · rintro (rfl | ⟨_, huw⟩ | ⟨_, huw⟩)
      · exact hxu.symm
      · exact huw
      · exact huw
  have hx_not :
      x ∉ ((G.neighborFinset x).filter (G.Adj u)) ∪ ((distTwo G x).filter (G.Adj u)) := by
    simp [distTwo]
  have hdisj :
      Disjoint ((G.neighborFinset x).filter (G.Adj u)) ((distTwo G x).filter (G.Adj u)) := by
    refine Finset.disjoint_left.mpr fun w hw_nbr hw_dist => ?_
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw_dist).1).2.2.1
      ((SimpleGraph.mem_neighborFinset G x w).mp (Finset.mem_filter.mp hw_nbr).1)
  rw [heq, Finset.card_insert_of_notMem hx_not, Finset.card_union_of_disjoint hdisj]
  omega

omit [Fintype V] [DecidableEq V] in
private lemma sum_filter_adj_comm {G : SimpleGraph V} [DecidableRel G.Adj] (A B : Finset V) :
    (∑ w ∈ B, (A.filter (G.Adj w)).card) = ∑ u ∈ A, (B.filter (G.Adj u)).card := by
  calc ∑ w ∈ B, (A.filter (G.Adj w)).card
      = ∑ w ∈ B, ∑ u ∈ A, if G.Adj w u then 1 else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.card_filter]
    _ = ∑ u ∈ A, ∑ w ∈ B, if G.Adj u w then 1 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
        simp [G.adj_comm]
    _ = ∑ u ∈ A, (B.filter (G.Adj u)).card := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_filter]

private lemma card_filter_singleton_eq {α : Type*} [DecidableEq α]
    (a : α) (p : α → Prop) [DecidablePred p] :
    (({a} : Finset α).filter p).card = if p a then 1 else 0 := by
  by_cases h : p a
  · have heq : ({a} : Finset α).filter p = {a} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, hx ▸ h⟩⟩
    rw [heq, Finset.card_singleton, ite_eq_left h]
  · have heq : ({a} : Finset α).filter p = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hp⟩
      exact h hp
    rw [heq, Finset.card_empty, ite_eq_right h]

private lemma nonempty_filter_singleton_iff {α : Type*} [DecidableEq α]
    (a : α) (p : α → Prop) [DecidablePred p] :
    (({a} : Finset α).filter p).Nonempty ↔ p a := by
  rw [← Finset.card_pos, card_filter_singleton_eq]
  by_cases h : p a <;> simp [h]

private lemma tripleNeighbors_eq_inter_commonNeighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    (x u v : V) :
    tripleNeighbors G x u v = commonNeighbors G x u ∩ commonNeighbors G x v := by
  ext s
  simp only [Finset.mem_inter]
  exact ⟨fun ⟨⟨hx, hu⟩, hv⟩ => ⟨⟨hx, hu⟩, ⟨hx, hv⟩⟩, fun ⟨⟨hx, hu⟩, ⟨_, hv⟩⟩ => ⟨⟨hx, hu⟩, hv⟩⟩

private lemma pair_inter_quad {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b} : Finset α) ∩ {a, b, c, d} = {a, b} := by
  ext s
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h => h.1, fun h => ⟨h, h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))⟩⟩

private lemma four_prop_even_pos_identities (a b c d : Prop)
    [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (h : (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0) = 2 ∨
         (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0) = 4) :
    ((if a then 1 else 0) =
      (if a ∧ b ∧ ¬ c ∧ ¬ d then 1 else 0) + (if a ∧ ¬ b ∧ c ∧ ¬ d then 1 else 0) +
      (if a ∧ ¬ b ∧ ¬ c ∧ d then 1 else 0) + (if a ∧ b ∧ c ∧ d then 1 else 0)) ∧
    ((if b then 1 else 0) =
      (if a ∧ b ∧ ¬ c ∧ ¬ d then 1 else 0) + (if ¬ a ∧ b ∧ c ∧ ¬ d then 1 else 0) +
      (if ¬ a ∧ b ∧ ¬ c ∧ d then 1 else 0) + (if a ∧ b ∧ c ∧ d then 1 else 0)) ∧
    ((if c then 1 else 0) =
      (if a ∧ ¬ b ∧ c ∧ ¬ d then 1 else 0) + (if ¬ a ∧ b ∧ c ∧ ¬ d then 1 else 0) +
      (if ¬ a ∧ ¬ b ∧ c ∧ d then 1 else 0) + (if a ∧ b ∧ c ∧ d then 1 else 0)) ∧
    ((if d then 1 else 0) =
      (if a ∧ ¬ b ∧ ¬ c ∧ d then 1 else 0) + (if ¬ a ∧ b ∧ ¬ c ∧ d then 1 else 0) +
      (if ¬ a ∧ ¬ b ∧ c ∧ d then 1 else 0) + (if a ∧ b ∧ c ∧ d then 1 else 0)) ∧
    ((1 : ℕ) =
      (if a ∧ b ∧ ¬ c ∧ ¬ d then 1 else 0) + (if a ∧ ¬ b ∧ c ∧ ¬ d then 1 else 0) +
      (if a ∧ ¬ b ∧ ¬ c ∧ d then 1 else 0) + (if ¬ a ∧ b ∧ c ∧ ¬ d then 1 else 0) +
      (if ¬ a ∧ b ∧ ¬ c ∧ d then 1 else 0) + (if ¬ a ∧ ¬ b ∧ c ∧ d then 1 else 0) +
      (if a ∧ b ∧ c ∧ d then 1 else 0)) ∧
    ((if b ∧ c then 1 else 0) =
      (if ¬ a ∧ b ∧ c ∧ ¬ d then 1 else 0) + (if a ∧ b ∧ c ∧ d then 1 else 0)) ∧
    ((if b ∧ d then 1 else 0) =
      (if ¬ a ∧ b ∧ ¬ c ∧ d then 1 else 0) + (if a ∧ b ∧ c ∧ d then 1 else 0)) ∧
    ((if c ∧ d then 1 else 0) =
      (if ¬ a ∧ ¬ b ∧ c ∧ d then 1 else 0) + (if a ∧ b ∧ c ∧ d then 1 else 0)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp [ha, hb, hc, hd] at h ⊢

private lemma four_indicator_partition_cards {α : Type*} (S : Finset α)
    (pA pB pC pD : α → Prop)
    [DecidablePred pA] [DecidablePred pB] [DecidablePred pC] [DecidablePred pD]
    (hpar : ∀ w ∈ S,
      (if pA w then 1 else 0) + (if pB w then 1 else 0) +
      (if pC w then 1 else 0) + (if pD w then 1 else 0) = 2 ∨
      (if pA w then 1 else 0) + (if pB w then 1 else 0) +
      (if pC w then 1 else 0) + (if pD w then 1 else 0) = 4) :
    let cAB := (S.filter (fun w => pA w ∧ pB w ∧ ¬ pC w ∧ ¬ pD w)).card
    let cAC := (S.filter (fun w => pA w ∧ ¬ pB w ∧ pC w ∧ ¬ pD w)).card
    let cAD := (S.filter (fun w => pA w ∧ ¬ pB w ∧ ¬ pC w ∧ pD w)).card
    let cBC := (S.filter (fun w => ¬ pA w ∧ pB w ∧ pC w ∧ ¬ pD w)).card
    let cBD := (S.filter (fun w => ¬ pA w ∧ pB w ∧ ¬ pC w ∧ pD w)).card
    let cCD := (S.filter (fun w => ¬ pA w ∧ ¬ pB w ∧ pC w ∧ pD w)).card
    let cAll := (S.filter (fun w => pA w ∧ pB w ∧ pC w ∧ pD w)).card
    (S.filter pA).card = cAB + cAC + cAD + cAll ∧
    (S.filter pB).card = cAB + cBC + cBD + cAll ∧
    (S.filter pC).card = cAC + cBC + cCD + cAll ∧
    (S.filter pD).card = cAD + cBD + cCD + cAll ∧
    S.card = cAB + cAC + cAD + cBC + cBD + cCD + cAll ∧
    (S.filter (fun w => pB w ∧ pC w)).card = cBC + cAll ∧
    (S.filter (fun w => pB w ∧ pD w)).card = cBD + cAll ∧
    (S.filter (fun w => pC w ∧ pD w)).card = cCD + cAll := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w hw =>
      (four_prop_even_pos_identities (pA w) (pB w) (pC w) (pD w) (hpar w hw)).1
  · simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w hw =>
      (four_prop_even_pos_identities (pA w) (pB w) (pC w) (pD w) (hpar w hw)).2.1
  · simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w hw =>
      (four_prop_even_pos_identities (pA w) (pB w) (pC w) (pD w) (hpar w hw)).2.2.1
  · simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w hw =>
      (four_prop_even_pos_identities (pA w) (pB w) (pC w) (pD w) (hpar w hw)).2.2.2.1
  · simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun w hw =>
      (four_prop_even_pos_identities (pA w) (pB w) (pC w) (pD w) (hpar w hw)).2.2.2.2.1
  · simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w hw =>
      (four_prop_even_pos_identities (pA w) (pB w) (pC w) (pD w) (hpar w hw)).2.2.2.2.2.1
  · simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w hw =>
      (four_prop_even_pos_identities (pA w) (pB w) (pC w) (pD w) (hpar w hw)).2.2.2.2.2.2.1
  · simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w hw =>
      (four_prop_even_pos_identities (pA w) (pB w) (pC w) (pD w) (hpar w hw)).2.2.2.2.2.2.2

private lemma card_distTwo_filter_adj_of_isolated {G : SimpleGraph V} [DecidableRel G.Adj]
    {x s : V} (hreg : G.IsRegularOfDegree 8) (hs : s ∈ G.neighborFinset x)
    (hiso : ∀ v ∈ G.neighborFinset x, ¬ G.Adj s v) :
    ((distTwo G x).filter (G.Adj s)).card = 7 := by
  have hsplit := neighborFinset_card_split hs
  have hdeg : (G.neighborFinset s).card = 8 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg s]
  have hempty : (G.neighborFinset x).filter (G.Adj s) = ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    exact fun hv => hiso v hv
  rw [hdeg, hempty, Finset.card_empty] at hsplit
  omega

private lemma singleton_localBlock_isolated {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x s : V} (hmem : ({s} : Finset V) ∈ localBlocks G x) :
    ∀ v ∈ G.neighborFinset x, ¬ G.Adj s v := by
  rcases hflat.localBlocks_trichotomy hmem with ⟨_, hiso⟩ | ⟨hge, _⟩ | ⟨hge, _⟩
  · exact fun v hv => hiso s (Finset.mem_singleton_self s) v hv
  · simp at hge
  · simp at hge

private lemma card_three_localBlock_props {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) (hreg : G.IsRegularOfDegree 8)
    {x : V} {P : Finset V} (hP : P ∈ localBlocks G x) (hPcard : P.card = 3) :
    (∀ u ∈ P, ((distTwo G x).filter (G.Adj u)).card = 5) ∧
    (∀ w ∈ distTwo G x, (P.filter (G.Adj w)).card ≤ 1) := by
  rcases hflat.localBlocks_trichotomy hP with ⟨hone, _⟩ | ⟨_, _, hclosed, hoddSq⟩ |
      ⟨_, _, Q, hQ, _, hdisj, hPQcard, hPQ, hQP, hbip⟩
  · omega
  · have hFcard : Fintype.card P = 3 := by rw [Fintype.card_coe, hPcard]
    refine ⟨?_, ?_⟩
    · intro u huP
      have hu_nbr : u ∈ G.neighborFinset x := localBlocks_subset_neighborFinset hP huP
      have hdeg_u : (G.neighborFinset u).card = 8 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
      have hfilt : (G.neighborFinset x).filter (G.Adj u) = P.filter (G.Adj u) := by
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hv, huv⟩ => ⟨hclosed u huP v hv huv, huv⟩,
          fun ⟨hv, huv⟩ => ⟨localBlocks_subset_neighborFinset hP hv, huv⟩⟩
      have hdeg_in : (P.filter (G.Adj u)).card = 2 := by
        rw [← card_univ_filter_coe P (G.Adj u)]
        exact oddSquareGraph_card_three_deg hFcard hoddSq ⟨u, huP⟩
      have hsplit := neighborFinset_card_split hu_nbr
      rw [hdeg_u, hfilt, hdeg_in] at hsplit
      omega
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨_, hwx, hxw, _⟩
      have hT := hflat.localBlock_nonBipartite_isTripleOddSubset hwx hxw hP hclosed
      have hcomp := oddSquareGraph_card_three_complete hFcard hoddSq
      have hle := tripleOddSubset_complete_card_le_one
        (by omega : 3 ≤ Fintype.card P) (by rw [hFcard]; exact ⟨1, rfl⟩)
        (fun u => G.loopless.irrefl u.1) hcomp hT
      rwa [card_univ_filter_coe P (G.Adj w)] at hle
  · have hP_fcard : Fintype.card P = 3 := by rw [Fintype.card_coe, hPcard]
    have hQ_fcard : Fintype.card Q = 3 := by rw [Fintype.card_coe]; omega
    have hdeg_two := (oddSquareBipartite_card_three_deg_two hP_fcard hQ_fcard hbip).1
    refine ⟨?_, ?_⟩
    · intro u huP
      have hu_nbr : u ∈ G.neighborFinset x := localBlocks_subset_neighborFinset hP huP
      have hdeg_u : (G.neighborFinset u).card = 8 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
      have hfilt : (G.neighborFinset x).filter (G.Adj u) = Q.filter (G.Adj u) := by
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hv, huv⟩ => ⟨hPQ u huP v hv huv, huv⟩,
          fun ⟨hv, huv⟩ => ⟨localBlocks_subset_neighborFinset hQ hv, huv⟩⟩
      have hdeg_in : (Q.filter (G.Adj u)).card = 2 := by
        rw [← card_univ_filter_coe Q (G.Adj u)]
        exact hdeg_two ⟨u, huP⟩
      have hsplit := neighborFinset_card_split hu_nbr
      rw [hdeg_u, hfilt, hdeg_in] at hsplit
      omega
    · -- Obtain the reverse bipartite incidence structure by applying the trichotomy to `Q`.
      obtain ⟨uSeed, huSeed⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      obtain ⟨vSeed, hvSeed⟩ := (hbip.1 ⟨uSeed, huSeed⟩).1
      have huvSeed : G.Adj uSeed vSeed.1 := (Finset.mem_filter.mp hvSeed).2
      have hbipRev : IsOddSquareBipartite (fun v : Q => fun u : P => G.Adj v.1 u.1) := by
        rcases hflat.localBlocks_trichotomy hQ with ⟨hQ1, _⟩ | ⟨_, _, hQclosed, _⟩ |
            ⟨_, _, P', hP', _, _, _, hQP', _, hbipQ⟩
        · omega
        · exfalso
          have huQ : uSeed ∈ Q :=
            hQclosed vSeed.1 vSeed.2 uSeed (localBlocks_subset_neighborFinset hP huSeed) huvSeed.symm
          exact Finset.disjoint_left.mp hdisj huSeed huQ
        · have huP' : uSeed ∈ P' :=
            hQP' vSeed.1 vSeed.2 uSeed (localBlocks_subset_neighborFinset hP huSeed) huvSeed.symm
          have hP'_eq : P' = P := by
            by_contra hne
            exact Finset.disjoint_left.mp (localBlocks_pairwiseDisjoint G x hP' hP hne) huP' huSeed
          subst hP'_eq
          exact hbipQ
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨_, hwx, hxw, _⟩
      have hrow := hflat.localBlock_bipartite_row_zero_or_odd hwx hxw hQ hP
        (fun v hv u hu hvu => hQP v hv u hu hvu.symm)
      have hle := (oddSquareBipartite_card_three_deg_two hQ_fcard hP_fcard hbipRev).2.2
        (Finset.univ.filter fun u : P => G.Adj w u.1) hrow
      rwa [card_univ_filter_coe P (G.Adj w)] at hle

private lemma commonNeighbors_eq_biUnion_blocks {G : SimpleGraph V} [DecidableRel G.Adj]
    (x w : V) :
    commonNeighbors G x w = (localBlocks G x).biUnion (fun P => P.filter (G.Adj w)) := by
  ext u
  simp only [mem_commonNeighbors, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨hxu, hwu⟩
    have hu_nbr : u ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x u).mpr hxu
    exact ⟨localBlock G x u, Finset.mem_image.mpr ⟨u, hu_nbr, rfl⟩, mem_localBlock_self hu_nbr, hwu⟩
  · rintro ⟨P, hP, huP, hwu⟩
    exact ⟨(SimpleGraph.mem_neighborFinset G x u).mp (localBlocks_subset_neighborFinset hP huP), hwu⟩

private lemma even_card_touched_blocks {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x w : V} (hw : w ∈ distTwo G x) :
    Even ((localBlocks G x).filter (fun P => (P.filter (G.Adj w)).Nonempty)).card := by
  rcases Finset.mem_filter.mp hw with ⟨_, hwx, hxw, _⟩
  rw [even_iff_natCast_zmod2_eq_zero]
  have hdisj : (localBlocks G x : Set (Finset V)).PairwiseDisjoint (fun P => P.filter (G.Adj w)) := by
    intro P hP Q hQ hne
    exact (localBlocks_pairwiseDisjoint G x hP hQ hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard : (commonNeighbors G x w).card = ∑ P ∈ localBlocks G x, (P.filter (G.Adj w)).card := by
    rw [commonNeighbors_eq_biUnion_blocks, Finset.card_biUnion hdisj]
  have hcast :
      (((commonNeighbors G x w).card : ℕ) : ZMod 2) =
        ∑ P ∈ localBlocks G x, ((P.filter (G.Adj w)).card : ZMod 2) := by
    rw [hcard, Nat.cast_sum]
  have hzero : (((commonNeighbors G x w).card : ℕ) : ZMod 2) = 0 :=
    (even_iff_natCast_zmod2_eq_zero _).mp (hflat.1 x w hwx.symm)
  rw [hzero] at hcast
  have hterm :
      ∀ P ∈ localBlocks G x,
        ((P.filter (G.Adj w)).card : ZMod 2) =
          if (P.filter (G.Adj w)).Nonempty then 1 else 0 := by
    intro P hP
    by_cases hne : (P.filter (G.Adj w)).Nonempty
    · rw [ite_eq_left hne]
      have hpos : (P.filter (G.Adj w)).card ≠ 0 := Finset.card_ne_zero.mpr hne
      have hodd := (hflat.localBlocks_touch_zero_or_odd hwx hxw hP).resolve_left hpos
      exact (odd_iff_natCast_zmod2_eq_one _).mp hodd
    · rw [ite_eq_right hne, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole] at hcast
  exact hcast.symm

end DistanceTwoAccounting

section SixLocalBlocksCase

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No connected `8`-regular flat co-Eulerian graph of order at most `27` and `𝔽₂`-rank at most
`12` can have a vertex with six canonical local blocks. -/
theorem degreeEight_not_six_localBlocks
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G) (heul : IsEulerian G)
    (hreg : G.IsRegularOfDegree 8) (hcardLe : Fintype.card V ≤ 27)
    (hrankLe : Module.finrank (ZMod 2) (colSpace G) ≤ 12)
    (x : V) (hcnt : localBlockCount G x = 6) :
    False := by
  have hdeg_x : (G.neighborFinset x).card = 8 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
  have hrankLb := hflat.rank_ge_deg_add_localBlockCount_sub_two hconn heul hreg (by decide) x
  have hrankEq : Module.finrank (ZMod 2) (colSpace G) = 8 + localBlockCount G x - 2 := by omega
  have hall_distTwo :=
    hflat.distTwo_of_rank_eq_deg_add_localBlockCount_sub_two hconn heul hreg (by decide) hrankEq
  have hdist_card_eq := card_distTwo_add_deg_add_one_eq hall_distTwo
  have hdist_le : (distTwo G x).card ≤ 18 := by omega
  -- Split `localBlocks G x` into blocks of size `> 1` and singleton blocks.
  let bigBlocks := (localBlocks G x).filter (fun P => 1 < P.card)
  let singBlocks := (localBlocks G x).filter (fun P => P.card = 1)
  have hdisj_bs : Disjoint bigBlocks singBlocks := by
    refine Finset.disjoint_left.mpr fun P hbig hsing => ?_
    have hgt := (Finset.mem_filter.mp hbig).2
    have heq := (Finset.mem_filter.mp hsing).2
    omega
  have hunion_bs : bigBlocks ∪ singBlocks = localBlocks G x := by
    ext P
    simp only [bigBlocks, singBlocks, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hP, _⟩ | ⟨hP, _⟩) <;> exact hP
    · intro hP
      rcases hflat.localBlocks_odd_card hP with ⟨k, hk⟩
      by_cases hk0 : k = 0
      · exact Or.inr ⟨hP, by omega⟩
      · exact Or.inl ⟨hP, by omega⟩
  have hcard_bs : bigBlocks.card + singBlocks.card = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj_bs, hunion_bs]
    exact hcnt
  have hsum_bs : (∑ P ∈ bigBlocks, P.card) + (∑ P ∈ singBlocks, P.card) = 8 := by
    rw [← Finset.sum_union hdisj_bs, hunion_bs, sum_card_localBlocks, hdeg_x]
  have hsing_sum : (∑ P ∈ singBlocks, P.card) = singBlocks.card := by
    calc ∑ P ∈ singBlocks, P.card
        = ∑ _P ∈ singBlocks, 1 := Finset.sum_congr rfl fun P hP => (Finset.mem_filter.mp hP).2
      _ = singBlocks.card := by simp
  have hbig_lb : 3 * bigBlocks.card ≤ ∑ P ∈ bigBlocks, P.card := by
    calc 3 * bigBlocks.card
        = ∑ _P ∈ bigBlocks, 3 := by simp [mul_comm]
      _ ≤ ∑ P ∈ bigBlocks, P.card := by
          refine Finset.sum_le_sum fun P hP => ?_
          have hPmem : P ∈ localBlocks G x := (Finset.mem_filter.mp hP).1
          have hgt : 1 < P.card := (Finset.mem_filter.mp hP).2
          rcases hflat.localBlocks_odd_card hPmem with ⟨k, hk⟩
          omega
  have hbig_pos : 0 < bigBlocks.card := by
    by_contra h0
    have hempty : bigBlocks = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty, Finset.sum_empty, hsing_sum] at hsum_bs
    omega
  have hbig_card : bigBlocks.card = 1 := by omega
  obtain ⟨triBlock, hbig_eq⟩ := Finset.card_eq_one.mp hbig_card
  have htri_in_big : triBlock ∈ bigBlocks := by rw [hbig_eq]; exact Finset.mem_singleton_self _
  have htri_mem : triBlock ∈ localBlocks G x := (Finset.mem_filter.mp htri_in_big).1
  have htri_card : triBlock.card = 3 := by
    rw [hbig_eq, Finset.sum_singleton, hsing_sum] at hsum_bs
    omega
  have htri_props := card_three_localBlock_props hflat hreg htri_mem htri_card
  -- The remaining five neighbours form an isolated set `isoSet = N(x) \ triBlock`.
  let isoSet : Finset V := G.neighborFinset x \ triBlock
  have htri_sub : triBlock ⊆ G.neighborFinset x := localBlocks_subset_neighborFinset htri_mem
  have hiso_card : isoSet.card = 5 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr htri_sub, hdeg_x, htri_card]
  have hiso_isolated : ∀ s ∈ isoSet, ∀ v ∈ G.neighborFinset x, ¬ G.Adj s v := by
    intro s hs
    rcases Finset.mem_sdiff.mp hs with ⟨hs_nbr, hs_not_tri⟩
    have hblk_mem : localBlock G x s ∈ localBlocks G x := Finset.mem_image.mpr ⟨s, hs_nbr, rfl⟩
    have hblk_ne : localBlock G x s ≠ triBlock := fun h =>
      hs_not_tri (h ▸ mem_localBlock_self hs_nbr)
    have hblk_sing : localBlock G x s ∈ singBlocks := by
      have hmem_un : localBlock G x s ∈ bigBlocks ∪ singBlocks := by rw [hunion_bs]; exact hblk_mem
      rcases Finset.mem_union.mp hmem_un with hbig | hsing
      · rw [hbig_eq, Finset.mem_singleton] at hbig
        exact (hblk_ne hbig).elim
      · exact hsing
    have hcard1 : (localBlock G x s).card = 1 := (Finset.mem_filter.mp hblk_sing).2
    have hblk_eq_sing : localBlock G x s = {s} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
      have hs_in := mem_localBlock_self hs_nbr
      rw [ha, Finset.mem_singleton] at hs_in
      rwa [← hs_in] at ha
    exact singleton_localBlock_isolated hflat (hblk_eq_sing ▸ hblk_mem)
  have hiso_deg_distTwo : ∀ s ∈ isoSet, ((distTwo G x).filter (G.Adj s)).card = 7 := fun s hs =>
    card_distTwo_filter_adj_of_isolated hreg (Finset.mem_sdiff.mp hs).1 (hiso_isolated s hs)
  -- Index `isoSet` by `Fin 5` and define the binary signature vector on `isoSet`.
  let isoEquiv : Fin 5 ≃ isoSet :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hiso_card])).symm
  let sigVec : V → (Fin 5 → ZMod 2) := fun w i => if G.Adj w (isoEquiv i).1 then 1 else 0
  have hweight_eq : ∀ w : V, hammingWeight (sigVec w) = (isoSet.filter (G.Adj w)).card := by
    intro w
    unfold hammingWeight
    refine Finset.card_bij (fun i _ => (isoEquiv i).1) ?_ ?_ ?_
    · intro i hi
      have hval : sigVec w i = 1 := (Finset.mem_filter.mp hi).2
      have hadj : G.Adj w (isoEquiv i).1 := by
        by_contra hnot
        simp only [sigVec, hnot, ↓reduceIte] at hval
        exact absurd hval (by decide)
      exact Finset.mem_filter.mpr ⟨(isoEquiv i).2, hadj⟩
    · intro i _ j _ hij
      exact isoEquiv.injective (Subtype.ext hij)
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hs_iso, hws⟩
      refine ⟨isoEquiv.symm ⟨s, hs_iso⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [sigVec, hws]
      · simp
  have hoverlap_eq : ∀ u v : V,
      overlapCount (sigVec u) (sigVec v) =
        (isoSet.filter (fun s => G.Adj u s ∧ G.Adj v s)).card := by
    intro u v
    unfold overlapCount
    refine Finset.card_bij (fun i _ => (isoEquiv i).1) ?_ ?_ ?_
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hu_val, hv_val⟩
      have hu_adj : G.Adj u (isoEquiv i).1 := by
        by_contra hnot
        simp only [sigVec, hnot, ↓reduceIte] at hu_val
        exact absurd hu_val (by decide)
      have hv_adj : G.Adj v (isoEquiv i).1 := by
        by_contra hnot
        simp only [sigVec, hnot, ↓reduceIte] at hv_val
        exact absurd hv_val (by decide)
      exact Finset.mem_filter.mpr ⟨(isoEquiv i).2, hu_adj, hv_adj⟩
    · intro i _ j _ hij
      exact isoEquiv.injective (Subtype.ext hij)
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hs_iso, hus, hvs⟩
      refine ⟨isoEquiv.symm ⟨s, hs_iso⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · simp [sigVec, hus]
      · simp [sigVec, hvs]
      · simp
  have hsig_eq_isoFilter : ∀ u v : V,
      sigVec u = sigVec v → isoSet.filter (G.Adj u) = isoSet.filter (G.Adj v) := by
    intro u v huv
    ext s
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hs_iso
    have hpt := congr_fun huv (isoEquiv.symm ⟨s, hs_iso⟩)
    simp only [sigVec, Equiv.apply_symm_apply] at hpt
    by_cases hu : G.Adj u s <;> by_cases hv : G.Adj v s
    · simp [hu, hv]
    · simp [hu, hv] at hpt
    · simp [hu, hv] at hpt
    · simp [hu, hv]
  have hcomm_split : ∀ w : V,
      commonNeighbors G x w = (triBlock.filter (G.Adj w)) ∪ (isoSet.filter (G.Adj w)) := by
    intro w
    ext u
    simp only [mem_commonNeighbors, Finset.mem_union, Finset.mem_filter, isoSet, Finset.mem_sdiff,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hxu, hwu⟩
      by_cases hu_tri : u ∈ triBlock
      · exact Or.inl ⟨hu_tri, hwu⟩
      · exact Or.inr ⟨⟨hxu, hu_tri⟩, hwu⟩
    · rintro (⟨hu_tri, hwu⟩ | ⟨⟨hxu, _⟩, hwu⟩)
      · exact ⟨(SimpleGraph.mem_neighborFinset G x u).mp (htri_sub hu_tri), hwu⟩
      · exact ⟨hxu, hwu⟩
  have hdisj_tri_iso : Disjoint triBlock isoSet := Finset.disjoint_sdiff
  have htriple_split : ∀ u v : V,
      tripleNeighbors G x u v =
        (triBlock.filter (fun s => G.Adj u s ∧ G.Adj v s)) ∪
        (isoSet.filter (fun s => G.Adj u s ∧ G.Adj v s)) := by
    intro u v
    ext s
    simp only [mem_tripleNeighbors, Finset.mem_union, Finset.mem_filter, isoSet, Finset.mem_sdiff,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hxs, hus, hvs⟩
      by_cases hs_tri : s ∈ triBlock
      · exact Or.inl ⟨hs_tri, hus, hvs⟩
      · exact Or.inr ⟨⟨hxs, hs_tri⟩, hus, hvs⟩
    · rintro (⟨hs_tri, hus, hvs⟩ | ⟨⟨hxs, _⟩, hus, hvs⟩)
      · exact ⟨(SimpleGraph.mem_neighborFinset G x s).mp (htri_sub hs_tri), hus, hvs⟩
      · exact ⟨hxs, hus, hvs⟩
  -- Partition `distTwo G x` by the unique neighbour in `triBlock` (if any).
  let adjSet : V → Finset V := fun y => (distTwo G x).filter (G.Adj y)
  let remSet : Finset V := (distTwo G x).filter (fun w => ∀ y ∈ triBlock, ¬ G.Adj w y)
  have htri_filter_eq_singleton : ∀ y ∈ triBlock, ∀ w ∈ adjSet y, triBlock.filter (G.Adj w) = {y} := by
    intro y hy w hw
    rcases Finset.mem_filter.mp hw with ⟨hw_dist, hyw⟩
    have hle := htri_props.2 w hw_dist
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      have hu_in : u ∈ triBlock.filter (G.Adj w) := hu
      have hy_in : y ∈ triBlock.filter (G.Adj w) := Finset.mem_filter.mpr ⟨hy, hyw.symm⟩
      have heq := Finset.card_le_one.mp hle u hu_in y hy_in
      exact Finset.mem_singleton.mpr heq
    · rw [Finset.card_singleton]
      exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hyw.symm⟩⟩
  have hadj_injOn : ∀ y ∈ triBlock, Set.InjOn sigVec (adjSet y : Set V) := by
    intro y hy u hu v hv huv
    by_contra hne
    have hu_dist : u ∈ distTwo G x := (Finset.mem_filter.mp hu).1
    have hv_dist : v ∈ distTwo G x := (Finset.mem_filter.mp hv).1
    rcases Finset.mem_filter.mp hu_dist with ⟨_, hux, _, hu_comm⟩
    rcases Finset.mem_filter.mp hv_dist with ⟨_, hvx, _, _⟩
    have hcomm_eq : commonNeighbors G x u = commonNeighbors G x v := by
      rw [hcomm_split u, hcomm_split v, htri_filter_eq_singleton y hy u hu,
        htri_filter_eq_singleton y hy v hv, hsig_eq_isoFilter u v huv]
    exact hflat.commonNeighbors_ne_of_ne hux hvx hne hu_comm hcomm_eq
  have hadj_ortho : ∀ y ∈ triBlock, IsOrthonormalFive ((adjSet y).image sigVec) := by
    intro y hy
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (hadj_injOn y hy)]
      exact htri_props.1 y hy
    · intro vec hvec
      rcases Finset.mem_image.mp hvec with ⟨w, hw, rfl⟩
      have hw_dist : w ∈ distTwo G x := (Finset.mem_filter.mp hw).1
      rcases Finset.mem_filter.mp hw_dist with ⟨_, hwx, _, _⟩
      have hdisj_w : Disjoint (triBlock.filter (G.Adj w)) (isoSet.filter (G.Adj w)) :=
        hdisj_tri_iso.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard_comm : (commonNeighbors G x w).card = 1 + hammingWeight (sigVec w) := by
        rw [hcomm_split w, Finset.card_union_of_disjoint hdisj_w,
          htri_filter_eq_singleton y hy w hw, Finset.card_singleton, hweight_eq w]
      rcases hflat.1 x w hwx.symm with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    · intro vecLeft hLeft vecRight hRight hne_vec
      rcases Finset.mem_image.mp hLeft with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hRight with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h => hne_vec (by rw [h])
      have hu_dist : u ∈ distTwo G x := (Finset.mem_filter.mp hu).1
      have hv_dist : v ∈ distTwo G x := (Finset.mem_filter.mp hv).1
      rcases Finset.mem_filter.mp hu_dist with ⟨_, hux, _, _⟩
      rcases Finset.mem_filter.mp hv_dist with ⟨_, hvx, _, _⟩
      have htri_inter : triBlock.filter (fun s => G.Adj u s ∧ G.Adj v s) = {y} := by
        ext s
        have hu_sing := htri_filter_eq_singleton y hy u hu
        have hv_sing := htri_filter_eq_singleton y hy v hv
        constructor
        · intro hs
          rcases Finset.mem_filter.mp hs with ⟨hs_tri, hus, _⟩
          have : s ∈ triBlock.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hs_tri, hus⟩
          rwa [hu_sing] at this
        · intro hs
          rw [Finset.mem_singleton.mp hs]
          exact Finset.mem_filter.mpr
            ⟨hy, (Finset.mem_filter.mp hu).2.symm, (Finset.mem_filter.mp hv).2.symm⟩
      have hdisj_uv :
          Disjoint (triBlock.filter (fun s => G.Adj u s ∧ G.Adj v s))
            (isoSet.filter (fun s => G.Adj u s ∧ G.Adj v s)) :=
        hdisj_tri_iso.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard_triple : (tripleNeighbors G x u v).card = 1 + overlapCount (sigVec u) (sigVec v) := by
        rw [htriple_split u v, Finset.card_union_of_disjoint hdisj_uv, htri_inter,
          Finset.card_singleton, hoverlap_eq u v]
      have hy_triple : y ∈ tripleNeighbors G x u v :=
        mem_tripleNeighbors.mpr
          ⟨(SimpleGraph.mem_neighborFinset G x y).mp (htri_sub hy),
            (Finset.mem_filter.mp hu).2.symm, (Finset.mem_filter.mp hv).2.symm⟩
      rcases hflat.odd_tripleNeighbors hux.symm hvx.symm huv ⟨y, hy_triple⟩ with ⟨k, hk⟩
      exact ⟨k, by omega⟩
  have hrem_injOn : Set.InjOn sigVec (remSet : Set V) := by
    intro u hu v hv huv
    by_contra hne
    rcases Finset.mem_filter.mp hu with ⟨hu_dist, hu_no⟩
    rcases Finset.mem_filter.mp hv with ⟨hv_dist, hv_no⟩
    rcases Finset.mem_filter.mp hu_dist with ⟨_, hux, _, hu_comm⟩
    rcases Finset.mem_filter.mp hv_dist with ⟨_, hvx, _, _⟩
    have hu_empty : triBlock.filter (G.Adj u) = ∅ := by
      ext s; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hs => hu_no s hs
    have hv_empty : triBlock.filter (G.Adj v) = ∅ := by
      ext s; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hs => hv_no s hs
    have hcomm_eq : commonNeighbors G x u = commonNeighbors G x v := by
      rw [hcomm_split u, hcomm_split v, hu_empty, hv_empty, Finset.empty_union, Finset.empty_union,
        hsig_eq_isoFilter u v huv]
    exact hflat.commonNeighbors_ne_of_ne hux hvx hne hu_comm hcomm_eq
  have hrem_even : ∀ vec ∈ remSet.image sigVec, vec ≠ 0 ∧ Even (hammingWeight vec) := by
    intro vec hvec
    rcases Finset.mem_image.mp hvec with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨hw_dist, hw_no⟩
    rcases Finset.mem_filter.mp hw_dist with ⟨_, hwx, _, hw_comm⟩
    have hw_empty : triBlock.filter (G.Adj w) = ∅ := by
      ext s; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hs => hw_no s hs
    have hcomm_iso : commonNeighbors G x w = isoSet.filter (G.Adj w) := by
      rw [hcomm_split w, hw_empty, Finset.empty_union]
    have hw_weight : hammingWeight (sigVec w) = (commonNeighbors G x w).card := by
      rw [hweight_eq w, hcomm_iso]
    refine ⟨?_, ?_⟩
    · intro hzero
      have hpos : 0 < hammingWeight (sigVec w) := by
        rw [hw_weight]
        exact Finset.card_pos.mpr hw_comm
      rw [hzero] at hpos
      have hzero_wt : hammingWeight (0 : Fin 5 → ZMod 2) = 0 := by
        unfold hammingWeight
        have hempty : (Finset.univ.filter fun i : Fin 5 => (0 : Fin 5 → ZMod 2) i = 1) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, Pi.zero_apply, true_and,
            Finset.notMem_empty, iff_false]
          decide
        rw [hempty, Finset.card_empty]
      omega
    · rw [hw_weight]
      exact hflat.1 x w hwx.symm
  have hcross_of_no_tri_common : ∀ {u v : V}, u ∈ distTwo G x → v ∈ distTwo G x → u ≠ v →
      (∀ s ∈ triBlock, ¬ (G.Adj u s ∧ G.Adj v s)) → AreCrossCompatible (sigVec u) (sigVec v) := by
    intro u v hu hv huv hno
    rcases Finset.mem_filter.mp hu with ⟨_, hux, _, _⟩
    rcases Finset.mem_filter.mp hv with ⟨_, hvx, _, _⟩
    have hempty : triBlock.filter (fun s => G.Adj u s ∧ G.Adj v s) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hs hus hvs
      exact hno s hs ⟨hus, hvs⟩
    have hover : overlapCount (sigVec u) (sigVec v) = (tripleNeighbors G x u v).card := by
      rw [hoverlap_eq u v, htriple_split u v, hempty, Finset.empty_union]
    rw [AreCrossCompatible, hover]
    by_cases hne : (tripleNeighbors G x u v).Nonempty
    · exact Or.inr (hflat.odd_tripleNeighbors hux.symm hvx.symm huv hne)
    · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne))
  have hdisj_adj : ∀ y ∈ triBlock, ∀ z ∈ triBlock, y ≠ z → Disjoint (adjSet y) (adjSet z) := by
    intro y hy z hz hyz
    refine Finset.disjoint_left.mpr fun w hwy hwz => ?_
    have hw_dist : w ∈ distTwo G x := (Finset.mem_filter.mp hwy).1
    have hy_in : y ∈ triBlock.filter (G.Adj w) :=
      Finset.mem_filter.mpr ⟨hy, (Finset.mem_filter.mp hwy).2.symm⟩
    have hz_in : z ∈ triBlock.filter (G.Adj w) :=
      Finset.mem_filter.mpr ⟨hz, (Finset.mem_filter.mp hwz).2.symm⟩
    exact hyz (Finset.card_le_one.mp (htri_props.2 w hw_dist) y hy_in z hz_in)
  have hdisj_adj_rem : ∀ y ∈ triBlock, Disjoint (adjSet y) remSet := by
    intro y hy
    refine Finset.disjoint_left.mpr fun w hwy hwrem => ?_
    exact (Finset.mem_filter.mp hwrem).2 y hy (Finset.mem_filter.mp hwy).2.symm
  -- Name the three vertices of `triBlock` and apply the `𝔽₂⁵` total-weight bound.
  obtain ⟨vertA, vertB, vertC, hAB, hAC, hBC, htri_eq⟩ := card_eq_three_decomp htri_card
  have hA_mem : vertA ∈ triBlock := by rw [htri_eq]; simp
  have hB_mem : vertB ∈ triBlock := by rw [htri_eq]; simp
  have hC_mem : vertC ∈ triBlock := by rw [htri_eq]; simp
  have hpart_union :
      adjSet vertA ∪ adjSet vertB ∪ adjSet vertC ∪ remSet = distTwo G x := by
    ext w
    simp only [adjSet, remSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
    · intro hw
      by_cases hA : G.Adj vertA w
      · exact Or.inl (Or.inl (Or.inl ⟨hw, hA⟩))
      · by_cases hB : G.Adj vertB w
        · exact Or.inl (Or.inl (Or.inr ⟨hw, hB⟩))
        · by_cases hC : G.Adj vertC w
          · exact Or.inl (Or.inr ⟨hw, hC⟩)
          · refine Or.inr ⟨hw, ?_⟩
            intro y hy hwy
            rw [htri_eq] at hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact hA hwy.symm
            · exact hB hwy.symm
            · exact hC hwy.symm
  have hdisj_AB : Disjoint (adjSet vertA) (adjSet vertB) := hdisj_adj vertA hA_mem vertB hB_mem hAB
  have hdisj_ABC : Disjoint (adjSet vertA ∪ adjSet vertB) (adjSet vertC) :=
    Finset.disjoint_union_left.mpr
      ⟨hdisj_adj vertA hA_mem vertC hC_mem hAC, hdisj_adj vertB hB_mem vertC hC_mem hBC⟩
  have hdisj_all_rem : Disjoint (adjSet vertA ∪ adjSet vertB ∪ adjSet vertC) remSet :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hdisj_adj_rem vertA hA_mem, hdisj_adj_rem vertB hB_mem⟩,
        hdisj_adj_rem vertC hC_mem⟩
  have hdist_card_split :
      (distTwo G x).card =
        (adjSet vertA).card + (adjSet vertB).card + (adjSet vertC).card + remSet.card := by
    rw [← hpart_union, Finset.card_union_of_disjoint hdisj_all_rem,
      Finset.card_union_of_disjoint hdisj_ABC, Finset.card_union_of_disjoint hdisj_AB]
  have hrem_le : remSet.card ≤ 3 := by
    have hA5 := htri_props.1 vertA hA_mem
    have hB5 := htri_props.1 vertB hB_mem
    have hC5 := htri_props.1 vertC hC_mem
    change (adjSet vertA).card = 5 at hA5
    change (adjSet vertB).card = 5 at hB5
    change (adjSet vertC).card = 5 at hC5
    omega
  have hcross_adj : ∀ y ∈ triBlock, ∀ z ∈ triBlock, y ≠ z →
      ∀ u ∈ (adjSet y).image sigVec, ∀ v ∈ (adjSet z).image sigVec, AreCrossCompatible u v := by
    intro y hy z hz hyz vecU hvecU vecV hvecV
    rcases Finset.mem_image.mp hvecU with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hvecV with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h =>
      Finset.disjoint_left.mp (hdisj_adj y hy z hz hyz) hu (h ▸ hv)
    refine hcross_of_no_tri_common (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 huv ?_
    intro s hs ⟨hus, hvs⟩
    have hsy : s = y := by
      have : s ∈ triBlock.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hs, hus⟩
      rwa [htri_filter_eq_singleton y hy u hu, Finset.mem_singleton] at this
    have hsz : s = z := by
      have : s ∈ triBlock.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hs, hvs⟩
      rwa [htri_filter_eq_singleton z hz v hv, Finset.mem_singleton] at this
    exact hyz (hsy.symm.trans hsz)
  have hcross_rem : ∀ y ∈ triBlock,
      ∀ u ∈ (adjSet y).image sigVec, ∀ v ∈ remSet.image sigVec, AreCrossCompatible u v := by
    intro y hy vecU hvecU vecV hvecV
    rcases Finset.mem_image.mp hvecU with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hvecV with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h =>
      Finset.disjoint_left.mp (hdisj_adj_rem y hy) hu (h ▸ hv)
    refine hcross_of_no_tri_common (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 huv ?_
    intro s hs ⟨_, hvs⟩
    exact (Finset.mem_filter.mp hv).2 s hs hvs
  have hub := f2_five_orthonormal_edge_sum_le_thirty_one
    (hadj_ortho vertA hA_mem) (hadj_ortho vertB hB_mem) (hadj_ortho vertC hC_mem)
    (hcross_adj vertA hA_mem vertB hB_mem hAB)
    (hcross_adj vertA hA_mem vertC hC_mem hAC)
    (hcross_adj vertB hB_mem vertC hC_mem hBC)
    (by rw [Finset.card_image_of_injOn hrem_injOn]; exact hrem_le)
    hrem_even
    (hcross_rem vertA hA_mem) (hcross_rem vertB hB_mem) (hcross_rem vertC hC_mem)
  have hsum_ub : (∑ w ∈ distTwo G x, hammingWeight (sigVec w)) ≤ 31 := by
    rw [← hpart_union, Finset.sum_union hdisj_all_rem, Finset.sum_union hdisj_ABC,
      Finset.sum_union hdisj_AB]
    rw [Finset.sum_image (hadj_injOn vertA hA_mem),
      Finset.sum_image (hadj_injOn vertB hB_mem),
      Finset.sum_image (hadj_injOn vertC hC_mem),
      Finset.sum_image hrem_injOn] at hub
    exact hub
  have hsum_lb : (∑ w ∈ distTwo G x, hammingWeight (sigVec w)) = 35 := by
    calc ∑ w ∈ distTwo G x, hammingWeight (sigVec w)
        = ∑ w ∈ distTwo G x, (isoSet.filter (G.Adj w)).card :=
          Finset.sum_congr rfl fun w _ => hweight_eq w
      _ = ∑ s ∈ isoSet, ((distTwo G x).filter (G.Adj s)).card :=
          sum_filter_adj_comm isoSet (distTwo G x)
      _ = ∑ _s ∈ isoSet, 7 := Finset.sum_congr rfl fun s hs => hiso_deg_distTwo s hs
      _ = isoSet.card * 7 := by simp
      _ = 35 := by rw [hiso_card]
  omega

end SixLocalBlocksCase

section FourLocalBlocksThreeThree

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma degreeEight_three_three_bothBlocks_card_le_nine
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x : V}
    {firstBlock secondBlock : Finset V} {firstSing secondSing : V}
    (hblocks : localBlocks G x = {firstBlock, secondBlock, {firstSing}, {secondSing}})
    (hfirstCard : firstBlock.card = 3) (hsecondCard : secondBlock.card = 3)
    (hfirstNeSecond : firstBlock ≠ secondBlock) (hsingNe : firstSing ≠ secondSing)
    (hfirst_le_one : ∀ w ∈ distTwo G x, (firstBlock.filter (G.Adj w)).card ≤ 1)
    (hsecond_le_one : ∀ w ∈ distTwo G x, (secondBlock.filter (G.Adj w)).card ≤ 1) :
    ((distTwo G x).filter (fun w =>
      (firstBlock.filter (G.Adj w)).Nonempty ∧
      (secondBlock.filter (G.Adj w)).Nonempty)).card ≤ 9 := by
  have hfirst_mem : firstBlock ∈ localBlocks G x := by
    rw [hblocks]
    exact Finset.mem_insert_self _ _
  have hsecond_mem : secondBlock ∈ localBlocks G x := by
    rw [hblocks]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hfirst_ne_singA : firstBlock ≠ {firstSing} := fun h => by
    have := congr_arg Finset.card h; simp [hfirstCard] at this
  have hfirst_ne_singB : firstBlock ≠ {secondSing} := fun h => by
    have := congr_arg Finset.card h; simp [hfirstCard] at this
  have hsecond_ne_singA : secondBlock ≠ {firstSing} := fun h => by
    have := congr_arg Finset.card h; simp [hsecondCard] at this
  have hsecond_ne_singB : secondBlock ≠ {secondSing} := fun h => by
    have := congr_arg Finset.card h; simp [hsecondCard] at this
  have hsingA_ne_singB : ({firstSing} : Finset V) ≠ {secondSing} := fun h =>
    hsingNe (Finset.singleton_injective h)
  have hdisj_FS : Disjoint firstBlock secondBlock :=
    localBlocks_pairwiseDisjoint G x hfirst_mem hsecond_mem hfirstNeSecond
  let bothBlocks := (distTwo G x).filter (fun w =>
    (firstBlock.filter (G.Adj w)).Nonempty ∧ (secondBlock.filter (G.Adj w)).Nonempty)
  let pickFirst : V → V := fun w =>
    if h : (firstBlock.filter (G.Adj w)).Nonempty then h.choose else w
  let pickSecond : V → V := fun w =>
    if h : (secondBlock.filter (G.Adj w)).Nonempty then h.choose else w
  have hpickFirst_eq : ∀ w ∈ bothBlocks,
      pickFirst w ∈ firstBlock ∧ firstBlock.filter (G.Adj w) = {pickFirst w} := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw_dist, hwF, _⟩
    have hch : pickFirst w ∈ firstBlock.filter (G.Adj w) := by
      dsimp only [pickFirst]
      rw [dite_eq_left hwF]
      exact hwF.choose_spec
    refine ⟨(Finset.mem_filter.mp hch).1, ?_⟩
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      exact Finset.mem_singleton.mpr
        (Finset.card_le_one.mp (hfirst_le_one w hw_dist) u hu (pickFirst w) hch)
    · rw [Finset.card_singleton]
      exact Finset.card_pos.mpr ⟨pickFirst w, hch⟩
  have hpickSecond_eq : ∀ w ∈ bothBlocks,
      pickSecond w ∈ secondBlock ∧ secondBlock.filter (G.Adj w) = {pickSecond w} := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw_dist, _, hwS⟩
    have hch : pickSecond w ∈ secondBlock.filter (G.Adj w) := by
      dsimp only [pickSecond]
      rw [dite_eq_left hwS]
      exact hwS.choose_spec
    refine ⟨(Finset.mem_filter.mp hch).1, ?_⟩
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      exact Finset.mem_singleton.mpr
        (Finset.card_le_one.mp (hsecond_le_one w hw_dist) u hu (pickSecond w) hch)
    · rw [Finset.card_singleton]
      exact Finset.card_pos.mpr ⟨pickSecond w, hch⟩
  have hcomm_cases : ∀ w ∈ bothBlocks,
      commonNeighbors G x w = {pickFirst w, pickSecond w} ∨
      commonNeighbors G x w = {pickFirst w, pickSecond w, firstSing, secondSing} := by
    intro w hw
    have hw_dist : w ∈ distTwo G x := (Finset.mem_filter.mp hw).1
    have hwx : w ≠ x := (Finset.mem_filter.mp hw_dist).2.1
    have hF := (hpickFirst_eq w hw).2
    have hS := (hpickSecond_eq w hw).2
    have hdisj_all :
        (localBlocks G x : Set (Finset V)).PairwiseDisjoint (fun P => P.filter (G.Adj w)) := by
      intro P hP Q hQ hne
      exact (localBlocks_pairwiseDisjoint G x hP hQ hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcomm_card : (commonNeighbors G x w).card =
        1 + 1 + (if G.Adj w firstSing then 1 else 0) + (if G.Adj w secondSing then 1 else 0) := by
      rw [commonNeighbors_eq_biUnion_blocks, Finset.card_biUnion hdisj_all, hblocks]
      rw [Finset.sum_insert (by simp [hfirstNeSecond, hfirst_ne_singA, hfirst_ne_singB]),
        Finset.sum_insert (by simp [hsecond_ne_singA, hsecond_ne_singB]),
        Finset.sum_insert (by simp [hsingA_ne_singB]),
        Finset.sum_singleton, hF, hS, Finset.card_singleton, Finset.card_singleton,
        card_filter_singleton_eq firstSing (G.Adj w),
        card_filter_singleton_eq secondSing (G.Adj w)]
      omega
    have hev : Even (commonNeighbors G x w).card := hflat.1 x w hwx.symm
    by_cases hA : G.Adj w firstSing <;> by_cases hB : G.Adj w secondSing
    · refine Or.inr ?_
      ext u
      rw [commonNeighbors_eq_biUnion_blocks, hblocks]
      simp only [Finset.biUnion_insert, Finset.singleton_biUnion, Finset.mem_union, hF, hS,
        Finset.mem_singleton, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro (rfl | rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, hA⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hB⟩))
    · simp only [ite_eq_left hA, ite_eq_right hB] at hcomm_card
      rcases hev with ⟨k, hk⟩
      omega
    · simp only [ite_eq_right hA, ite_eq_left hB] at hcomm_card
      rcases hev with ⟨k, hk⟩
      omega
    · refine Or.inl ?_
      ext u
      rw [commonNeighbors_eq_biUnion_blocks, hblocks]
      simp only [Finset.biUnion_insert, Finset.singleton_biUnion, Finset.mem_union, hF, hS,
        Finset.mem_singleton, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro (rfl | rfl | ⟨rfl, hadj⟩ | ⟨rfl, hadj⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hA hadj).elim
        · exact (hB hadj).elim
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
  have hinj_both : Set.InjOn (fun w => (pickFirst w, pickSecond w)) (bothBlocks : Set V) := by
    intro u hu v hv huv
    have hpf : pickFirst u = pickFirst v := congr_arg Prod.fst huv
    have hps : pickSecond u = pickSecond v := congr_arg Prod.snd huv
    by_contra hne
    have hpf_ne_ps : pickFirst u ≠ pickSecond u := fun heq =>
      Finset.disjoint_left.mp hdisj_FS (hpickFirst_eq u hu).1 (heq ▸ (hpickSecond_eq u hu).1)
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hu).1 with ⟨_, hux, _, hu_comm⟩
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hv).1 with ⟨_, hvx, _, _⟩
    rcases hcomm_cases u hu with hu2 | hu4 <;> rcases hcomm_cases v hv with hv2 | hv4
    · exact hflat.commonNeighbors_ne_of_ne hux hvx hne hu_comm (by rw [hu2, hv2, hpf, hps])
    · have htriple : tripleNeighbors G x u v = {pickFirst u, pickSecond u} := by
        rw [tripleNeighbors_eq_inter_commonNeighbors, hu2, hv4, ← hpf, ← hps]
        exact pair_inter_quad _ _ _ _
      have hodd := hflat.odd_tripleNeighbors hux.symm hvx.symm hne
        ⟨pickFirst u, by rw [htriple]; exact Finset.mem_insert_self _ _⟩
      rw [htriple, Finset.card_pair hpf_ne_ps] at hodd
      exact not_odd_of_even_nat (by decide : Even 2) hodd
    · have htriple : tripleNeighbors G x u v = {pickFirst u, pickSecond u} := by
        rw [tripleNeighbors_eq_inter_commonNeighbors, hu4, hv2, ← hpf, ← hps, Finset.inter_comm]
        exact pair_inter_quad _ _ _ _
      have hodd := hflat.odd_tripleNeighbors hux.symm hvx.symm hne
        ⟨pickFirst u, by rw [htriple]; exact Finset.mem_insert_self _ _⟩
      rw [htriple, Finset.card_pair hpf_ne_ps] at hodd
      exact not_odd_of_even_nat (by decide : Even 2) hodd
    · exact hflat.commonNeighbors_ne_of_ne hux hvx hne hu_comm (by rw [hu4, hv4, hpf, hps])
  have hsub : bothBlocks.image (fun w => (pickFirst w, pickSecond w)) ⊆ firstBlock ×ˢ secondBlock := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    exact Finset.mem_product.mpr ⟨(hpickFirst_eq w hw).1, (hpickSecond_eq w hw).1⟩
  calc bothBlocks.card
      = (bothBlocks.image (fun w => (pickFirst w, pickSecond w))).card :=
        (Finset.card_image_of_injOn hinj_both).symm
    _ ≤ (firstBlock ×ˢ secondBlock).card := Finset.card_le_card hsub
    _ = firstBlock.card * secondBlock.card := Finset.card_product _ _
    _ = 9 := by rw [hfirstCard, hsecondCard]

/-- No `8`-regular flat co-Eulerian graph of order at most `27` can have four canonical local blocks
of sizes `{3, 3, 1, 1}` at a vertex. -/
theorem degreeEight_not_three_three_one_one
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) (hreg : G.IsRegularOfDegree 8)
    (hcardLe : Fintype.card V ≤ 27) {x : V}
    {firstBlock secondBlock : Finset V} {firstSing secondSing : V}
    (hblocks : localBlocks G x = {firstBlock, secondBlock, {firstSing}, {secondSing}})
    (hfirstCard : firstBlock.card = 3) (hsecondCard : secondBlock.card = 3)
    (hfirstNeSecond : firstBlock ≠ secondBlock) (hsingNe : firstSing ≠ secondSing) :
    False := by
  have hdeg_x : (G.neighborFinset x).card = 8 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
  have hdist_le : (distTwo G x).card ≤ 18 := by
    have hle := card_distTwo_add_deg_add_one_le (G := G) x
    omega
  have hfirst_mem : firstBlock ∈ localBlocks G x := by
    rw [hblocks]
    exact Finset.mem_insert_self _ _
  have hsecond_mem : secondBlock ∈ localBlocks G x := by
    rw [hblocks]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hfirst_props := card_three_localBlock_props hflat hreg hfirst_mem hfirstCard
  have hsecond_props := card_three_localBlock_props hflat hreg hsecond_mem hsecondCard
  let tFirst : V → Prop := fun w => (firstBlock.filter (G.Adj w)).Nonempty
  let tSecond : V → Prop := fun w => (secondBlock.filter (G.Adj w)).Nonempty
  have hedge_first : ((distTwo G x).filter tFirst).card = 15 := by
    calc ((distTwo G x).filter tFirst).card
        = ∑ w ∈ distTwo G x, if tFirst w then 1 else 0 := by rw [Finset.card_filter]
      _ = ∑ w ∈ distTwo G x, (firstBlock.filter (G.Adj w)).card := by
          refine Finset.sum_congr rfl fun w hw => ?_
          by_cases h : tFirst w
          · rw [ite_eq_left h]
            have hpos := Finset.card_pos.mpr h
            have hle := hfirst_props.2 w hw
            omega
          · rw [ite_eq_right h, Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      _ = ∑ u ∈ firstBlock, ((distTwo G x).filter (G.Adj u)).card :=
          sum_filter_adj_comm firstBlock (distTwo G x)
      _ = ∑ _u ∈ firstBlock, 5 := Finset.sum_congr rfl fun u hu => hfirst_props.1 u hu
      _ = 15 := by simp [hfirstCard]
  have hedge_second : ((distTwo G x).filter tSecond).card = 15 := by
    calc ((distTwo G x).filter tSecond).card
        = ∑ w ∈ distTwo G x, if tSecond w then 1 else 0 := by rw [Finset.card_filter]
      _ = ∑ w ∈ distTwo G x, (secondBlock.filter (G.Adj w)).card := by
          refine Finset.sum_congr rfl fun w hw => ?_
          by_cases h : tSecond w
          · rw [ite_eq_left h]
            have hpos := Finset.card_pos.mpr h
            have hle := hsecond_props.2 w hw
            omega
          · rw [ite_eq_right h, Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      _ = ∑ u ∈ secondBlock, ((distTwo G x).filter (G.Adj u)).card :=
          sum_filter_adj_comm secondBlock (distTwo G x)
      _ = ∑ _u ∈ secondBlock, 5 := Finset.sum_congr rfl fun u hu => hsecond_props.1 u hu
      _ = 15 := by simp [hsecondCard]
  have hboth_le : ((distTwo G x).filter (fun w => tFirst w ∧ tSecond w)).card ≤ 9 :=
    degreeEight_three_three_bothBlocks_card_le_nine hflat hblocks hfirstCard hsecondCard
      hfirstNeSecond hsingNe hfirst_props.2 hsecond_props.2
  have hunion_le : (((distTwo G x).filter tFirst) ∪ ((distTwo G x).filter tSecond)).card ≤
      (distTwo G x).card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hinter_eq :
      ((distTwo G x).filter tFirst) ∩ ((distTwo G x).filter tSecond) =
        (distTwo G x).filter (fun w => tFirst w ∧ tSecond w) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨⟨hw, h1⟩, ⟨_, h2⟩⟩ => ⟨hw, h1, h2⟩, fun ⟨hw, h1, h2⟩ => ⟨⟨hw, h1⟩, ⟨hw, h2⟩⟩⟩
  have hinc :=
    Finset.card_union_add_card_inter ((distTwo G x).filter tFirst) ((distTwo G x).filter tSecond)
  rw [hinter_eq] at hinc
  omega

end FourLocalBlocksThreeThree

section FourLocalBlocksFiveOne

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Shared `|V| = 27` disjoint-triangles contradiction for a `{5, 1, 1, 1}` local block partition
with `|distTwo G x| = 18` and a vertex `z ∈ distTwo G x` whose common-neighbour set with `x` is a
pair of isolated singletons `{singA, singB}`. -/
private lemma degreeEight_fiveBlock_disjoint_triangles_false
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) (hreg : G.IsRegularOfDegree 8)
    (hcardLe : Fintype.card V ≤ 27) {x : V}
    {mainBlock : Finset V} {singA singB singC : V}
    (hblocks : localBlocks G x = {mainBlock, {singA}, {singB}, {singC}})
    (hsAB : singA ≠ singB) (hsAC : singA ≠ singC) (hsBC : singB ≠ singC)
    (hdistCard : (distTwo G x).card = 18)
    {z : V} (hz_dist : z ∈ distTwo G x)
    (hz_comm : commonNeighbors G x z = {singA, singB}) :
    False := by
  have hdeg_x : (G.neighborFinset x).card = 8 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
  have hdeg_z : (G.neighborFinset z).card = 8 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg z]
  have hcard_eq_total : 1 + (G.neighborFinset x).card + (distTwo G x).card = Fintype.card V := by
    have hle := card_distTwo_add_deg_add_one_le (G := G) x
    omega
  have hall_distTwo := mem_distTwo_of_card_eq hcard_eq_total
  have hmain_mem : mainBlock ∈ localBlocks G x := by rw [hblocks]; simp
  have hsingA_mem : ({singA} : Finset V) ∈ localBlocks G x := by rw [hblocks]; simp
  have hsingB_mem : ({singB} : Finset V) ∈ localBlocks G x := by rw [hblocks]; simp
  have hsingC_mem : ({singC} : Finset V) ∈ localBlocks G x := by rw [hblocks]; simp
  have hsingA_nbr : singA ∈ G.neighborFinset x :=
    localBlocks_subset_neighborFinset hsingA_mem (Finset.mem_singleton_self _)
  have hsingB_nbr : singB ∈ G.neighborFinset x :=
    localBlocks_subset_neighborFinset hsingB_mem (Finset.mem_singleton_self _)
  have hsingC_nbr : singC ∈ G.neighborFinset x :=
    localBlocks_subset_neighborFinset hsingC_mem (Finset.mem_singleton_self _)
  have hisoA : ∀ v ∈ G.neighborFinset x, ¬ G.Adj singA v :=
    singleton_localBlock_isolated hflat hsingA_mem
  have hisoB : ∀ v ∈ G.neighborFinset x, ¬ G.Adj singB v :=
    singleton_localBlock_isolated hflat hsingB_mem
  rcases Finset.mem_filter.mp hz_dist with ⟨_, hzx, hxz, _⟩
  -- Identify the six active neighbours of `z` as `N(z) \ {singA, singB}`.
  let activeR := (G.neighborFinset z).filter
    (fun w => (G.neighborFinset x ∩ G.neighborFinset w).Nonempty)
  have hactive_eq : activeR = G.neighborFinset z \ {singA, singB} := by
    ext w
    simp only [activeR, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨hwz, ⟨u, hu⟩⟩
      rcases Finset.mem_inter.mp hu with ⟨hux, huw⟩
      have hwu : G.Adj w u := (SimpleGraph.mem_neighborFinset G w u).mp huw
      refine ⟨hwz, ?_, ?_⟩
      · rintro rfl; exact hisoA u hux hwu
      · rintro rfl; exact hisoB u hux hwu
    · rintro ⟨hwz, hwA, hwB⟩
      have hzw : G.Adj z w := (SimpleGraph.mem_neighborFinset G z w).mp hwz
      have hwx : w ≠ x := fun h => hxz (h ▸ hzw.symm)
      have hxw : ¬ G.Adj x w := by
        intro hadj
        have hw_in : w ∈ commonNeighbors G x z := mem_commonNeighbors.mpr ⟨hadj, hzw⟩
        rw [hz_comm, Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | rfl
        · exact hwA rfl
        · exact hwB rfl
      have hw_dist : w ∈ distTwo G x := hall_distTwo w hwx hxw
      exact ⟨hwz, (Finset.mem_filter.mp hw_dist).2.2.2⟩
  have hpair_sub : ({singA, singB} : Finset V) ⊆ G.neighborFinset z := by
    intro u hu
    have hu_comm : u ∈ commonNeighbors G x z := by rw [hz_comm]; exact hu
    exact (SimpleGraph.mem_neighborFinset G z u).mpr (mem_commonNeighbors.mp hu_comm).2
  have hactive_card : activeR.card = 6 := by
    rw [hactive_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub, hdeg_z,
      Finset.card_pair hsAB]
  have hactive_sub_erase : activeR ⊆ (distTwo G x).erase z := by
    intro w hw
    rw [hactive_eq] at hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwz, hw_not⟩
    have hzw : G.Adj z w := (SimpleGraph.mem_neighborFinset G z w).mp hwz
    have hw_ne_z : w ≠ z := hzw.ne.symm
    have hwx : w ≠ x := fun h => hxz (h ▸ hzw.symm)
    have hxw : ¬ G.Adj x w := by
      intro hadj
      have hw_in : w ∈ commonNeighbors G x z := mem_commonNeighbors.mpr ⟨hadj, hzw⟩
      rw [hz_comm] at hw_in
      exact hw_not hw_in
    exact Finset.mem_erase.mpr ⟨hw_ne_z, hall_distTwo w hwx hxw⟩
  -- Split `activeR` into two disjoint `3 × 3` bipartite components between `N(x)` and `N(z)`.
  obtain ⟨leftFirst, rightFirst, leftSecond, rightSecond,
      hcompFirst, hcompSecond, hdisjL, _, hLF3, hRF3, hLS3, hRS3, hunionR⟩ :=
    hflat.exists_two_disjoint_three_components_of_six_active hxz hactive_card
  -- Define the auxiliary codegree-two graph `auxGraph` on `N(x)`.
  let auxGraph : SimpleGraph (G.neighborFinset x) :=
    { Adj := fun u v =>
        u ≠ v ∧ ∃ w ∈ (distTwo G x).erase z, commonNeighbors G x w = {u.1, v.1}
      symm := ⟨fun u v ⟨hne, w, hw, hcomm⟩ =>
        ⟨hne.symm, w, hw, by rw [hcomm, Finset.pair_comm]⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  -- Every `3 × 3` bipartite component with `R ⊆ activeR` induces a triangle on `L` in `auxGraph`.
  have hcomp_triangle : ∀ {L R : Finset V},
      IsBipartiteComponent G x z L R → L.card = 3 → R.card = 3 → R ⊆ activeR →
      let tri : Finset (G.neighborFinset x) := Finset.univ.filter (fun u => u.1 ∈ L)
      tri.card = 3 ∧ ∀ u ∈ tri, ∀ v ∈ tri, u ≠ v → auxGraph.Adj u v := by
    intro L R hcomp hL3 hR3 hRsub
    dsimp only
    have htri_card : (Finset.univ.filter (fun u : G.neighborFinset x => u.1 ∈ L)).card = 3 := by
      rw [card_univ_filter_coe (G.neighborFinset x) (fun u => u ∈ L)]
      have hfeq : (G.neighborFinset x).filter (fun u => u ∈ L) = L := by
        ext u
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hu => hcomp.1 hu
      rw [hfeq, hL3]
    have hR_img_sub : R.image (commonNeighbors G x) ⊆ L.powersetCard 2 := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨w, hwR, rfl⟩
      have hw_er : w ∈ (distTwo G x).erase z := hactive_sub_erase (hRsub hwR)
      have hw_dist : w ∈ distTwo G x := (Finset.mem_erase.mp hw_er).2
      rcases Finset.mem_filter.mp hw_dist with ⟨_, hwx, _, hw_comm⟩
      have hcomm_sub : commonNeighbors G x w ⊆ L := by
        intro u hu
        rcases mem_commonNeighbors.mp hu with ⟨hxu, hwu⟩
        exact hcomp.2.2.2.2.2.1 w hwR u ((SimpleGraph.mem_neighborFinset G x u).mpr hxu) hwu.symm
      have hle3 : (commonNeighbors G x w).card ≤ 3 := by
        calc (commonNeighbors G x w).card ≤ L.card := Finset.card_le_card hcomm_sub
          _ = 3 := hL3
      have hpos : 0 < (commonNeighbors G x w).card := Finset.card_pos.mpr hw_comm
      rcases hflat.1 x w hwx.symm with ⟨k, hk⟩
      exact Finset.mem_powersetCard.mpr ⟨hcomm_sub, by omega⟩
    have hR_injOn : Set.InjOn (commonNeighbors G x) (R : Set V) := by
      intro u hu v hv huv
      by_contra hne
      have hu_dist : u ∈ distTwo G x := (Finset.mem_erase.mp (hactive_sub_erase (hRsub hu))).2
      have hv_dist : v ∈ distTwo G x := (Finset.mem_erase.mp (hactive_sub_erase (hRsub hv))).2
      rcases Finset.mem_filter.mp hu_dist with ⟨_, hux, _, hu_comm⟩
      rcases Finset.mem_filter.mp hv_dist with ⟨_, hvx, _, _⟩
      exact hflat.commonNeighbors_ne_of_ne hux hvx hne hu_comm huv
    have hpow_card : (L.powersetCard 2).card = 3 := by
      rw [Finset.card_powersetCard, hL3]; decide
    have hR_img_eq : R.image (commonNeighbors G x) = L.powersetCard 2 :=
      Finset.eq_of_subset_of_card_le hR_img_sub
        (by rw [Finset.card_image_of_injOn hR_injOn, hR3, hpow_card])
    refine ⟨htri_card, ?_⟩
    intro u hu v hv huv
    have huL : u.1 ∈ L := (Finset.mem_filter.mp hu).2
    have hvL : v.1 ∈ L := (Finset.mem_filter.mp hv).2
    have huv_val : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
    have hpair_mem : ({u.1, v.1} : Finset V) ∈ R.image (commonNeighbors G x) := by
      rw [hR_img_eq, Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair huv_val⟩
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    rcases Finset.mem_image.mp hpair_mem with ⟨w, hwR, hw_eq⟩
    exact ⟨huv, w, hactive_sub_erase (hRsub hwR), hw_eq⟩
  have hRF_sub : rightFirst ⊆ activeR := by
    dsimp only [activeR]; rw [← hunionR]; exact Finset.subset_union_left
  have hRS_sub : rightSecond ⊆ activeR := by
    dsimp only [activeR]; rw [← hunionR]; exact Finset.subset_union_right
  have htriFirst := hcomp_triangle hcompFirst hLF3 hRF3 hRF_sub
  have htriSecond := hcomp_triangle hcompSecond hLS3 hRS3 hRS_sub
  -- Apply the disjoint-triangles obstruction with independent set `mainBlock` and non-edge `{singA, singB}`.
  let mainSub : Finset (G.neighborFinset x) := Finset.univ.filter (fun u => u.1 ∈ mainBlock)
  let aVert : G.neighborFinset x := ⟨singA, hsingA_nbr⟩
  let bVert : G.neighborFinset x := ⟨singB, hsingB_nbr⟩
  let cVert : G.neighborFinset x := ⟨singC, hsingC_nbr⟩
  have hcover : ∀ u : G.neighborFinset x, u ∈ mainSub ∨ u = aVert ∨ u = bVert ∨ u = cVert := by
    intro u
    have hu_bi : u.1 ∈ (localBlocks G x).biUnion id := by
      rw [localBlocks_biUnion]; exact u.2
    rw [hblocks] at hu_bi
    simp only [Finset.biUnion_insert, Finset.singleton_biUnion, id_eq, Finset.mem_union,
      Finset.mem_singleton] at hu_bi
    rcases hu_bi with huM | huA | huB | huC
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huM⟩)
    · exact Or.inr (Or.inl (Subtype.ext huA))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext huB)))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext huC)))
  have hmain_indep : ∀ u ∈ mainSub, ∀ v ∈ mainSub, ¬ auxGraph.Adj u v := by
    intro u hu v hv ⟨huv, w, hw_er, hw_eq⟩
    have hw_dist : w ∈ distTwo G x := (Finset.mem_erase.mp hw_er).2
    rcases Finset.mem_filter.mp hw_dist with ⟨_, hwx, hxw, _⟩
    have huM : u.1 ∈ mainBlock := (Finset.mem_filter.mp hu).2
    have hvM : v.1 ∈ mainBlock := (Finset.mem_filter.mp hv).2
    have huv_val : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
    have hfilt : mainBlock.filter (G.Adj w) = {u.1, v.1} := by
      ext t
      constructor
      · intro ht
        rcases Finset.mem_filter.mp ht with ⟨htM, hwt⟩
        have ht_comm : t ∈ commonNeighbors G x w :=
          mem_commonNeighbors.mpr
            ⟨(SimpleGraph.mem_neighborFinset G x t).mp (localBlocks_subset_neighborFinset hmain_mem htM),
              hwt⟩
        rwa [hw_eq] at ht_comm
      · intro ht
        have ht_comm : t ∈ commonNeighbors G x w := by rw [hw_eq]; exact ht
        have hwt : G.Adj w t := (mem_commonNeighbors.mp ht_comm).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨huM, hwt⟩
        · exact Finset.mem_filter.mpr ⟨hvM, hwt⟩
    have htouch := hflat.localBlocks_touch_zero_or_odd hwx hxw hmain_mem
    rw [hfilt, Finset.card_pair huv_val] at htouch
    rcases htouch with hz | hodd
    · omega
    · exact not_odd_of_even_nat (by decide : Even 2) hodd
  have hnonedge : ¬ auxGraph.Adj aVert bVert := by
    rintro ⟨_, w, hw_er, hw_eq⟩
    rcases Finset.mem_erase.mp hw_er with ⟨hwz, hw_dist⟩
    rcases Finset.mem_filter.mp hw_dist with ⟨_, hwx, _, hw_comm⟩
    exact hflat.commonNeighbors_ne_of_ne hwx hzx hwz hw_comm (hw_eq.trans hz_comm.symm)
  have hdisj_tri :
      Disjoint (Finset.univ.filter (fun u : G.neighborFinset x => u.1 ∈ leftFirst))
        (Finset.univ.filter (fun u : G.neighborFinset x => u.1 ∈ leftSecond)) := by
    refine Finset.disjoint_left.mpr fun u huL huR => ?_
    exact Finset.disjoint_left.mp hdisjL (Finset.mem_filter.mp huL).2 (Finset.mem_filter.mp huR).2
  exact no_two_disjoint_triangles_of_independent_and_nonedge auxGraph mainSub aVert bVert cVert
    hcover hmain_indep hnonedge
    (Finset.univ.filter (fun u : G.neighborFinset x => u.1 ∈ leftFirst))
    (Finset.univ.filter (fun u : G.neighborFinset x => u.1 ∈ leftSecond))
    hdisj_tri htriFirst.1 htriSecond.1 htriFirst.2 htriSecond.2

/-- In a `{5, 1, 1, 1}` local block partition where the `5`-block is a bowtie, the triple-touching
subset of `distTwo G x` has cardinality at most `4`. -/
private lemma degreeEight_fiveBlock_bowtie_triple_le_four
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) (hreg : G.IsRegularOfDegree 8) {x : V}
    {mainBlock : Finset V} {singA singB singC : V}
    (hblocks : localBlocks G x = {mainBlock, {singA}, {singB}, {singC}})
    (hmainCard : mainBlock.card = 5)
    (hsAB : singA ≠ singB) (hsAC : singA ≠ singC) (hsBC : singB ≠ singC)
    (hclosed : ∀ u ∈ mainBlock, ∀ v ∈ G.neighborFinset x, G.Adj u v → v ∈ mainBlock)
    {center : mainBlock}
    (hbowtie : IsBowtieGraph (fun u v : mainBlock => G.Adj u.1 v.1) center) :
    ((distTwo G x).filter (fun w => (mainBlock.filter (G.Adj w)).card = 3)).card ≤ 4 := by
  have hmain_mem : mainBlock ∈ localBlocks G x := by rw [hblocks]; simp
  have hsingA_mem : ({singA} : Finset V) ∈ localBlocks G x := by rw [hblocks]; simp
  have hsingB_mem : ({singB} : Finset V) ∈ localBlocks G x := by rw [hblocks]; simp
  have hsingC_mem : ({singC} : Finset V) ∈ localBlocks G x := by rw [hblocks]; simp
  have hmain_sub : mainBlock ⊆ G.neighborFinset x := localBlocks_subset_neighborFinset hmain_mem
  have hFcard : Fintype.card mainBlock = 5 := by rw [Fintype.card_coe, hmainCard]
  let leaves : Finset V := mainBlock.erase center.1
  let singSet : Finset V := {singA, singB, singC}
  have hleaves_card : leaves.card = 4 := by
    rw [Finset.card_erase_of_mem center.2, hmainCard]
  have hsing_card : singSet.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hsAB, hsAC]), Finset.card_pair hsBC]
  have hdisj_MS : Disjoint mainBlock singSet := by
    refine Finset.disjoint_left.mpr fun u huM huS => ?_
    simp only [singSet, Finset.mem_insert, Finset.mem_singleton] at huS
    have hneA : mainBlock ≠ {singA} := fun h => by
      have := congr_arg Finset.card h; simp [hmainCard] at this
    have hneB : mainBlock ≠ {singB} := fun h => by
      have := congr_arg Finset.card h; simp [hmainCard] at this
    have hneC : mainBlock ≠ {singC} := fun h => by
      have := congr_arg Finset.card h; simp [hmainCard] at this
    rcases huS with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp
        (localBlocks_pairwiseDisjoint G x hmain_mem hsingA_mem hneA) huM (Finset.mem_singleton_self _)
    · exact Finset.disjoint_left.mp
        (localBlocks_pairwiseDisjoint G x hmain_mem hsingB_mem hneB) huM (Finset.mem_singleton_self _)
    · exact Finset.disjoint_left.mp
        (localBlocks_pairwiseDisjoint G x hmain_mem hsingC_mem hneC) huM (Finset.mem_singleton_self _)
  have hnbr_eq : G.neighborFinset x = mainBlock ∪ singSet := by
    have hbi := localBlocks_biUnion G x
    rw [hblocks] at hbi
    rw [← hbi]
    ext u
    simp [singSet, Finset.biUnion_insert, Finset.singleton_biUnion]
    tauto
  have hleaf_distTwo_deg : ∀ u ∈ leaves, ((distTwo G x).filter (G.Adj u)).card = 5 := by
    intro u hu
    rcases Finset.mem_erase.mp hu with ⟨hu_ne, huM⟩
    have hu_nbr : u ∈ G.neighborFinset x := hmain_sub huM
    have hdeg_u : (G.neighborFinset u).card = 8 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    have hfilt : (G.neighborFinset x).filter (G.Adj u) = mainBlock.filter (G.Adj u) := by
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hv, huv⟩ => ⟨hclosed u huM v hv huv, huv⟩,
        fun ⟨hv, huv⟩ => ⟨hmain_sub hv, huv⟩⟩
    have hdeg_in : (mainBlock.filter (G.Adj u)).card = 2 := by
      rw [← card_univ_filter_coe mainBlock (G.Adj u)]
      exact hbowtie.2.2.2 ⟨u, huM⟩ (fun h => hu_ne (congr_arg Subtype.val h))
    have hsplit := neighborFinset_card_split hu_nbr
    rw [hdeg_u, hfilt, hdeg_in] at hsplit
    omega
  have hspec : ∀ w ∈ distTwo G x,
      (mainBlock.filter (G.Adj w)).card = 0 ∨
      (mainBlock.filter (G.Adj w)).card = 1 ∨
      ((mainBlock.filter (G.Adj w)).card = 3 ∧ ¬ G.Adj w center.1) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hwx, hxw, _⟩
    have hT := hflat.localBlock_nonBipartite_isTripleOddSubset hwx hxw hmain_mem hclosed
    have hb := bowtie_tripleOddSubset_spec hFcard hbowtie hT
    rw [card_univ_filter_coe mainBlock (G.Adj w)] at hb
    rcases hb with h0 | h1 | ⟨h3, hc_not⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · refine Or.inr (Or.inr ⟨h3, ?_⟩)
      intro hadj
      exact hc_not (Finset.mem_filter.mpr ⟨Finset.mem_univ center, hadj⟩)
  -- Transfer `tripleTouch` via `leaves ≃ Fin 4` and `singSet ≃ Fin 3`.
  let leafEquiv : Fin 4 ≃ leaves :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hleaves_card])).symm
  let singEquiv : Fin 3 ≃ singSet :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hsing_card])).symm
  let tripleTouch := (distTwo G x).filter (fun w => (mainBlock.filter (G.Adj w)).card = 3)
  let sig : V → Finset (Fin 4) × Finset (Fin 3) := fun w =>
    (Finset.univ.filter (fun i : Fin 4 => G.Adj w (leafEquiv i).1),
     Finset.univ.filter (fun j : Fin 3 => G.Adj w (singEquiv j).1))
  let triples := tripleTouch.image sig
  have hleaf_card_eq : ∀ w : V, (sig w).1.card = (leaves.filter (G.Adj w)).card := by
    intro w
    refine Finset.card_bij (fun i _ => (leafEquiv i).1) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(leafEquiv i).2, (Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ hij
      exact leafEquiv.injective (Subtype.ext hij)
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huL, hwu⟩
      exact ⟨leafEquiv.symm ⟨u, huL⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hwu⟩, by simp⟩
  have hsing_card_eq : ∀ w : V, (sig w).2.card = (singSet.filter (G.Adj w)).card := by
    intro w
    refine Finset.card_bij (fun j _ => (singEquiv j).1) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨(singEquiv j).2, (Finset.mem_filter.mp hj).2⟩
    · intro j _ k _ hjk
      exact singEquiv.injective (Subtype.ext hjk)
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huS, hwu⟩
      exact ⟨singEquiv.symm ⟨u, huS⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hwu⟩, by simp⟩
  have hleaf_inter_eq : ∀ u v : V,
      ((sig u).1 ∩ (sig v).1).card = (leaves.filter (fun s => G.Adj u s ∧ G.Adj v s)).card := by
    intro u v
    refine Finset.card_bij (fun i _ => (leafEquiv i).1) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_inter.mp hi with ⟨hu, hv⟩
      exact Finset.mem_filter.mpr
        ⟨(leafEquiv i).2, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩
    · intro i _ j _ hij
      exact leafEquiv.injective (Subtype.ext hij)
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsL, hus, hvs⟩
      refine ⟨leafEquiv.symm ⟨s, hsL⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hus⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hvs⟩
  have hsing_inter_eq : ∀ u v : V,
      ((sig u).2 ∩ (sig v).2).card = (singSet.filter (fun s => G.Adj u s ∧ G.Adj v s)).card := by
    intro u v
    refine Finset.card_bij (fun j _ => (singEquiv j).1) ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_inter.mp hj with ⟨hu, hv⟩
      exact Finset.mem_filter.mpr
        ⟨(singEquiv j).2, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩
    · intro j _ k _ hjk
      exact singEquiv.injective (Subtype.ext hjk)
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsS, hus, hvs⟩
      refine ⟨singEquiv.symm ⟨s, hsS⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hus⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hvs⟩
  have hmain_eq_leaves_of_triple : ∀ w ∈ tripleTouch,
      mainBlock.filter (G.Adj w) = leaves.filter (G.Adj w) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw_dist, hcard3⟩
    have hc_not : ¬ G.Adj w center.1 := by
      rcases hspec w hw_dist with h0 | h1 | ⟨_, hc⟩
      · omega
      · omega
      · exact hc
    ext u
    simp only [leaves, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨huM, hwu⟩
      refine ⟨⟨?_, huM⟩, hwu⟩
      rintro rfl
      exact hc_not hwu
    · rintro ⟨⟨_, huM⟩, hwu⟩
      exact ⟨huM, hwu⟩
  have hcomm_split : ∀ w : V,
      commonNeighbors G x w = (mainBlock.filter (G.Adj w)) ∪ (singSet.filter (G.Adj w)) := by
    intro w
    ext u
    simp only [mem_commonNeighbors, Finset.mem_union, Finset.mem_filter,
      ← SimpleGraph.mem_neighborFinset G x u, hnbr_eq]
    tauto
  have hinj_sig : Set.InjOn sig (tripleTouch : Set V) := by
    intro u hu v hv huv
    by_contra hne
    have hu_dist : u ∈ distTwo G x := (Finset.mem_filter.mp hu).1
    have hv_dist : v ∈ distTwo G x := (Finset.mem_filter.mp hv).1
    rcases Finset.mem_filter.mp hu_dist with ⟨_, hux, _, hu_comm⟩
    rcases Finset.mem_filter.mp hv_dist with ⟨_, hvx, _, _⟩
    have hfst := congr_arg Prod.fst huv
    have hsnd := congr_arg Prod.snd huv
    have hL_eq : leaves.filter (G.Adj u) = leaves.filter (G.Adj v) := by
      ext s
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro hsL
      have hmem := Finset.ext_iff.mp hfst (leafEquiv.symm ⟨s, hsL⟩)
      simpa [sig] using hmem
    have hS_eq : singSet.filter (G.Adj u) = singSet.filter (G.Adj v) := by
      ext s
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro hsS
      have hmem := Finset.ext_iff.mp hsnd (singEquiv.symm ⟨s, hsS⟩)
      simpa [sig] using hmem
    have hcomm_eq : commonNeighbors G x u = commonNeighbors G x v := by
      rw [hcomm_split u, hcomm_split v, hmain_eq_leaves_of_triple u hu,
        hmain_eq_leaves_of_triple v hv, hL_eq, hS_eq]
    exact hflat.commonNeighbors_ne_of_ne hux hvx hne hu_comm hcomm_eq
  -- Verify the three hypotheses of `bowtie_triple_subset_card_le_four`.
  have hshape : ∀ p ∈ triples, p.1.card = 3 ∧ Odd p.2.card := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    have hw_dist : w ∈ distTwo G x := (Finset.mem_filter.mp hw).1
    have hcard3 : (mainBlock.filter (G.Adj w)).card = 3 := (Finset.mem_filter.mp hw).2
    rcases Finset.mem_filter.mp hw_dist with ⟨_, hwx, _, _⟩
    have h1 : (sig w).1.card = 3 := by
      rw [hleaf_card_eq w, ← hmain_eq_leaves_of_triple w hw, hcard3]
    have hdisj_w : Disjoint (mainBlock.filter (G.Adj w)) (singSet.filter (G.Adj w)) :=
      hdisj_MS.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcomm_card : (commonNeighbors G x w).card = 3 + (sig w).2.card := by
      rw [hcomm_split w, Finset.card_union_of_disjoint hdisj_w, hcard3, hsing_card_eq w]
    rcases hflat.1 x w hwx.symm with ⟨k, hk⟩
    exact ⟨h1, ⟨k - 2, by omega⟩⟩
  have hpair : ∀ p ∈ triples, ∀ q ∈ triples, p ≠ q →
      (p.1 ∩ q.1).card + (p.2 ∩ q.2).card = 0 ∨
      Odd ((p.1 ∩ q.1).card + (p.2 ∩ q.2).card) := by
    intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hpq (by rw [h])
    have hu_dist : u ∈ distTwo G x := (Finset.mem_filter.mp hu).1
    have hv_dist : v ∈ distTwo G x := (Finset.mem_filter.mp hv).1
    rcases Finset.mem_filter.mp hu_dist with ⟨_, hux, _, _⟩
    rcases Finset.mem_filter.mp hv_dist with ⟨_, hvx, _, _⟩
    have hc_not_u : ¬ G.Adj u center.1 := by
      rcases hspec u hu_dist with h0 | h1 | ⟨_, hc⟩
      · have := (Finset.mem_filter.mp hu).2; omega
      · have := (Finset.mem_filter.mp hu).2; omega
      · exact hc
    have htriple_eq :
        tripleNeighbors G x u v =
          (leaves.filter (fun s => G.Adj u s ∧ G.Adj v s)) ∪
          (singSet.filter (fun s => G.Adj u s ∧ G.Adj v s)) := by
      ext s
      simp only [mem_tripleNeighbors, Finset.mem_union, Finset.mem_filter,
        ← SimpleGraph.mem_neighborFinset G x s, hnbr_eq, leaves, Finset.mem_erase]
      constructor
      · rintro ⟨hsM | hsS, hus, hvs⟩
        · refine Or.inl ⟨⟨?_, hsM⟩, hus, hvs⟩
          rintro rfl
          exact hc_not_u hus
        · exact Or.inr ⟨hsS, hus, hvs⟩
      · rintro (⟨⟨_, hsM⟩, hus, hvs⟩ | ⟨hsS, hus, hvs⟩)
        · exact ⟨Or.inl hsM, hus, hvs⟩
        · exact ⟨Or.inr hsS, hus, hvs⟩
    have hdisj_LS :
        Disjoint (leaves.filter (fun s => G.Adj u s ∧ G.Adj v s))
          (singSet.filter (fun s => G.Adj u s ∧ G.Adj v s)) :=
      (hdisj_MS.mono_left (Finset.erase_subset _ _)).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_eq : ((sig u).1 ∩ (sig v).1).card + ((sig u).2 ∩ (sig v).2).card =
        (tripleNeighbors G x u v).card := by
      rw [hleaf_inter_eq u v, hsing_inter_eq u v, htriple_eq,
        Finset.card_union_of_disjoint hdisj_LS]
    rw [hsum_eq]
    by_cases hne : (tripleNeighbors G x u v).Nonempty
    · exact Or.inr (hflat.odd_tripleNeighbors hux.symm hvx.symm huv hne)
    · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne))
  have hleaf : ∀ ℓ : Fin 4, (triples.filter (fun p => ℓ ∈ p.1)).card < 5 →
      ∃ s : Finset (Fin 3), Odd s.card ∧ ∀ p ∈ triples,
        ((if ℓ ∈ p.1 then 1 else 0) + (s ∩ p.2).card) = 0 ∨
        Odd ((if ℓ ∈ p.1 then 1 else 0) + (s ∩ p.2).card) := by
    intro ℓ hlt
    let u : V := (leafEquiv ℓ).1
    have huL : u ∈ leaves := (leafEquiv ℓ).2
    have huM : u ∈ mainBlock := (Finset.mem_erase.mp huL).2
    have hfilt_eq :
        (triples.filter (fun p => ℓ ∈ p.1)).card = (tripleTouch.filter (G.Adj u)).card := by
      symm
      refine Finset.card_bij (fun w _ => sig w) ?_ ?_ ?_
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwT, huw⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem sig hwT, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, huw.symm⟩
      · intro a ha b hb hab
        exact hinj_sig (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpT, hℓp⟩
        rcases Finset.mem_image.mp hpT with ⟨w, hwT, rfl⟩
        have hwu : G.Adj w u := (Finset.mem_filter.mp hℓp).2
        exact ⟨w, Finset.mem_filter.mpr ⟨hwT, hwu.symm⟩, rfl⟩
    have hsub_u : tripleTouch.filter (G.Adj u) ⊆ (distTwo G x).filter (G.Adj u) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have hdiff_pos : 0 < (((distTwo G x).filter (G.Adj u)) \ (tripleTouch.filter (G.Adj u))).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_u, hleaf_distTwo_deg u huL]
      omega
    obtain ⟨wSingle, hwSingle⟩ := Finset.card_pos.mp hdiff_pos
    rcases Finset.mem_sdiff.mp hwSingle with ⟨hwSingle_u, hwSingle_notT⟩
    rcases Finset.mem_filter.mp hwSingle_u with ⟨hwSingle_dist, huwSingle⟩
    have hwSingle_not : wSingle ∉ tripleTouch := fun h =>
      hwSingle_notT (Finset.mem_filter.mpr ⟨h, huwSingle⟩)
    have hmain_single : mainBlock.filter (G.Adj wSingle) = {u} := by
      have hu_in : u ∈ mainBlock.filter (G.Adj wSingle) :=
        Finset.mem_filter.mpr ⟨huM, huwSingle.symm⟩
      have hcard_one : (mainBlock.filter (G.Adj wSingle)).card = 1 := by
        rcases hspec wSingle hwSingle_dist with h0 | h1 | ⟨h3, _⟩
        · have := Finset.card_pos.mpr ⟨u, hu_in⟩; omega
        · exact h1
        · exact (hwSingle_not (Finset.mem_filter.mpr ⟨hwSingle_dist, h3⟩)).elim
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        exact Finset.mem_singleton.mpr
          (Finset.card_le_one.mp (by omega : (mainBlock.filter (G.Adj wSingle)).card ≤ 1)
            v hv u hu_in)
      · rw [Finset.card_singleton]; exact Finset.card_pos.mpr ⟨u, hu_in⟩
    rcases Finset.mem_filter.mp hwSingle_dist with ⟨_, hwSingle_ne_x, _, _⟩
    have hs_odd : Odd (sig wSingle).2.card := by
      have hdisj_w : Disjoint (mainBlock.filter (G.Adj wSingle)) (singSet.filter (G.Adj wSingle)) :=
        hdisj_MS.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcomm_card : (commonNeighbors G x wSingle).card = 1 + (sig wSingle).2.card := by
        rw [hcomm_split wSingle, Finset.card_union_of_disjoint hdisj_w, hmain_single,
          Finset.card_singleton, hsing_card_eq wSingle]
      rcases hflat.1 x wSingle hwSingle_ne_x.symm with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    refine ⟨(sig wSingle).2, hs_odd, ?_⟩
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hwT, rfl⟩
    have hne : wSingle ≠ w := fun h => hwSingle_not (h ▸ hwT)
    have hw_dist : w ∈ distTwo G x := (Finset.mem_filter.mp hwT).1
    rcases Finset.mem_filter.mp hw_dist with ⟨_, hwx, _, _⟩
    have htriple_eq :
        tripleNeighbors G x wSingle w =
          (({u} : Finset V).filter (G.Adj w)) ∪
          (singSet.filter (fun s => G.Adj wSingle s ∧ G.Adj w s)) := by
      ext s
      simp only [mem_tripleNeighbors, Finset.mem_union, Finset.mem_filter,
        ← SimpleGraph.mem_neighborFinset G x s, hnbr_eq]
      constructor
      · rintro ⟨hsM | hsS, hwSs, hws⟩
        · have hs_in : s ∈ mainBlock.filter (G.Adj wSingle) := Finset.mem_filter.mpr ⟨hsM, hwSs⟩
          rw [hmain_single] at hs_in
          exact Or.inl ⟨hs_in, hws⟩
        · exact Or.inr ⟨hsS, hwSs, hws⟩
      · rintro (⟨hsu, hws⟩ | ⟨hsS, hwSs, hws⟩)
        · rcases Finset.mem_singleton.mp hsu with rfl
          exact ⟨Or.inl huM, huwSingle.symm, hws⟩
        · exact ⟨Or.inr hsS, hwSs, hws⟩
    have hdisj_uS :
        Disjoint (({u} : Finset V).filter (G.Adj w))
          (singSet.filter (fun s => G.Adj wSingle s ∧ G.Adj w s)) :=
      (hdisj_MS.mono_left (Finset.singleton_subset_iff.mpr huM)).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hu_term : (({u} : Finset V).filter (G.Adj w)).card = if ℓ ∈ (sig w).1 then 1 else 0 := by
      rw [card_filter_singleton_eq u (G.Adj w)]
      have hiff : ℓ ∈ (sig w).1 ↔ G.Adj w u := by
        simp [sig, u]
      by_cases h : G.Adj w u <;> simp [hiff, h]
    have hsum_eq :
        (if ℓ ∈ (sig w).1 then 1 else 0) + ((sig wSingle).2 ∩ (sig w).2).card =
          (tripleNeighbors G x wSingle w).card := by
      rw [← hu_term, hsing_inter_eq wSingle w, htriple_eq,
        Finset.card_union_of_disjoint hdisj_uS]
    rw [hsum_eq]
    by_cases hne_tr : (tripleNeighbors G x wSingle w).Nonempty
    · exact Or.inr (hflat.odd_tripleNeighbors hwSingle_ne_x.symm hwx.symm hne hne_tr)
    · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne_tr))
  have hle := (bowtie_triple_subset_card_le_four triples hshape hpair hleaf).1
  rwa [Finset.card_image_of_injOn hinj_sig] at hle

/-- No connected `8`-regular flat co-Eulerian graph of odd order at most `27` can have four
canonical local blocks of sizes `{5, 1, 1, 1}` at a vertex. -/
theorem degreeEight_not_five_one_one_one
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G) (heul : IsEulerian G)
    (hodd : Odd (Fintype.card V)) (hreg : G.IsRegularOfDegree 8)
    (hcardLe : Fintype.card V ≤ 27) {x : V}
    {mainBlock : Finset V} {singA singB singC : V}
    (hblocks : localBlocks G x = {mainBlock, {singA}, {singB}, {singC}})
    (hmainCard : mainBlock.card = 5)
    (hsAB : singA ≠ singB) (hsAC : singA ≠ singC) (hsBC : singB ≠ singC) :
    False := by
  have hdeg_x : (G.neighborFinset x).card = 8 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
  have hmain_mem : mainBlock ∈ localBlocks G x := by rw [hblocks]; simp
  have hsingA_mem : ({singA} : Finset V) ∈ localBlocks G x := by rw [hblocks]; simp
  have hsingB_mem : ({singB} : Finset V) ∈ localBlocks G x := by rw [hblocks]; simp
  have hsingC_mem : ({singC} : Finset V) ∈ localBlocks G x := by rw [hblocks]; simp
  have hmain_ne_A : mainBlock ≠ {singA} := fun h => by
    have := congr_arg Finset.card h; simp [hmainCard] at this
  have hmain_ne_B : mainBlock ≠ {singB} := fun h => by
    have := congr_arg Finset.card h; simp [hmainCard] at this
  have hmain_ne_C : mainBlock ≠ {singC} := fun h => by
    have := congr_arg Finset.card h; simp [hmainCard] at this
  have hsingA_ne_B : ({singA} : Finset V) ≠ {singB} := fun h => hsAB (Finset.singleton_injective h)
  have hsingA_ne_C : ({singA} : Finset V) ≠ {singC} := fun h => hsAC (Finset.singleton_injective h)
  have hsingB_ne_C : ({singB} : Finset V) ≠ {singC} := fun h => hsBC (Finset.singleton_injective h)
  have hsingA_nbr : singA ∈ G.neighborFinset x :=
    localBlocks_subset_neighborFinset hsingA_mem (Finset.mem_singleton_self _)
  have hsingB_nbr : singB ∈ G.neighborFinset x :=
    localBlocks_subset_neighborFinset hsingB_mem (Finset.mem_singleton_self _)
  have hsingC_nbr : singC ∈ G.neighborFinset x :=
    localBlocks_subset_neighborFinset hsingC_mem (Finset.mem_singleton_self _)
  have hsingA_deg : ((distTwo G x).filter (G.Adj singA)).card = 7 :=
    card_distTwo_filter_adj_of_isolated hreg hsingA_nbr
      (singleton_localBlock_isolated hflat hsingA_mem)
  have hsingB_deg : ((distTwo G x).filter (G.Adj singB)).card = 7 :=
    card_distTwo_filter_adj_of_isolated hreg hsingB_nbr
      (singleton_localBlock_isolated hflat hsingB_mem)
  have hsingC_deg : ((distTwo G x).filter (G.Adj singC)).card = 7 :=
    card_distTwo_filter_adj_of_isolated hreg hsingC_nbr
      (singleton_localBlock_isolated hflat hsingC_mem)
  -- `mainBlock` must be a closed non-bipartite `5`-vertex odd-square component.
  have hmain_closed_oddSq :
      (∀ u ∈ mainBlock, ∀ v ∈ G.neighborFinset x, G.Adj u v → v ∈ mainBlock) ∧
      IsOddSquareGraph (fun u v : mainBlock => G.Adj u.1 v.1) := by
    rcases hflat.localBlocks_trichotomy hmain_mem with ⟨h1, _⟩ | ⟨_, _, hclosed, hoddSq⟩ |
        ⟨_, _, Q, hQ, hQne, _, hQcard, _⟩
    · omega
    · exact ⟨hclosed, hoddSq⟩
    · exfalso
      rw [hblocks] at hQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl | rfl
      · exact hQne rfl
      · simp [hmainCard] at hQcard
      · simp [hmainCard] at hQcard
      · simp [hmainCard] at hQcard
  rcases hmain_closed_oddSq with ⟨hclosed, hoddSq⟩
  -- Define touch indicators for the four blocks on `distTwo G x`.
  let tMain : V → Prop := fun w => (mainBlock.filter (G.Adj w)).Nonempty
  let tA : V → Prop := fun w => G.Adj w singA
  let tB : V → Prop := fun w => G.Adj w singB
  let tC : V → Prop := fun w => G.Adj w singC
  have htouch_two_or_four : ∀ w ∈ distTwo G x,
      (if tMain w then 1 else 0) + (if tA w then 1 else 0) +
      (if tB w then 1 else 0) + (if tC w then 1 else 0) = 2 ∨
      (if tMain w then 1 else 0) + (if tA w then 1 else 0) +
      (if tB w then 1 else 0) + (if tC w then 1 else 0) = 4 := by
    intro w hw
    have hev := even_card_touched_blocks hflat hw
    have hfilt_card :
        ((localBlocks G x).filter (fun P => (P.filter (G.Adj w)).Nonempty)).card =
          (if tMain w then 1 else 0) + (if tA w then 1 else 0) +
          (if tB w then 1 else 0) + (if tC w then 1 else 0) := by
      rw [Finset.card_filter, hblocks]
      rw [Finset.sum_insert (by simp [hmain_ne_A, hmain_ne_B, hmain_ne_C]),
        Finset.sum_insert (by simp [hsingA_ne_B, hsingA_ne_C]),
        Finset.sum_insert (by simp [hsingB_ne_C]),
        Finset.sum_singleton]
      have hA_iff : (({singA} : Finset V).filter (G.Adj w)).Nonempty ↔ tA w :=
        nonempty_filter_singleton_iff singA (G.Adj w)
      have hB_iff : (({singB} : Finset V).filter (G.Adj w)).Nonempty ↔ tB w :=
        nonempty_filter_singleton_iff singB (G.Adj w)
      have hC_iff : (({singC} : Finset V).filter (G.Adj w)).Nonempty ↔ tC w :=
        nonempty_filter_singleton_iff singC (G.Adj w)
      simp only [hA_iff, hB_iff, hC_iff, tMain]
      omega
    have hpos : 0 < ((localBlocks G x).filter (fun P => (P.filter (G.Adj w)).Nonempty)).card := by
      rcases (Finset.mem_filter.mp hw).2.2.2 with ⟨u, hu⟩
      rcases mem_commonNeighbors.mp hu with ⟨hxu, hwu⟩
      have hu_nbr : u ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x u).mpr hxu
      refine Finset.card_pos.mpr ⟨localBlock G x u, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨u, hu_nbr, rfl⟩, ⟨u, Finset.mem_filter.mpr
          ⟨mem_localBlock_self hu_nbr, hwu⟩⟩⟩⟩
    rw [hfilt_card] at hev hpos
    rcases hev with ⟨k, hk⟩
    split_ifs at hk hpos ⊢ <;> omega
  -- Seven signature classes partitioning `distTwo G x`.
  let partMA := (distTwo G x).filter (fun w => tMain w ∧ tA w ∧ ¬ tB w ∧ ¬ tC w)
  let partMB := (distTwo G x).filter (fun w => tMain w ∧ ¬ tA w ∧ tB w ∧ ¬ tC w)
  let partMC := (distTwo G x).filter (fun w => tMain w ∧ ¬ tA w ∧ ¬ tB w ∧ tC w)
  let partAB := (distTwo G x).filter (fun w => ¬ tMain w ∧ tA w ∧ tB w ∧ ¬ tC w)
  let partAC := (distTwo G x).filter (fun w => ¬ tMain w ∧ tA w ∧ ¬ tB w ∧ tC w)
  let partBC := (distTwo G x).filter (fun w => ¬ tMain w ∧ ¬ tA w ∧ tB w ∧ tC w)
  let partAll := (distTwo G x).filter (fun w => tMain w ∧ tA w ∧ tB w ∧ tC w)
  have hcomm_partAB : ∀ w ∈ partAB, commonNeighbors G x w = {singA, singB} := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hnoM, hA, hB, hnoC⟩
    have hM_empty : mainBlock.filter (G.Adj w) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnoM
    ext u
    rw [commonNeighbors_eq_biUnion_blocks, hblocks]
    simp only [Finset.biUnion_insert, Finset.singleton_biUnion, Finset.mem_union, hM_empty,
      Finset.notMem_empty, false_or, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, hadj⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hnoC hadj).elim
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, hA⟩
      · exact Or.inr (Or.inl ⟨rfl, hB⟩)
  have hcomm_partAC : ∀ w ∈ partAC, commonNeighbors G x w = {singA, singC} := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hnoM, hA, hnoB, hC⟩
    have hM_empty : mainBlock.filter (G.Adj w) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnoM
    ext u
    rw [commonNeighbors_eq_biUnion_blocks, hblocks]
    simp only [Finset.biUnion_insert, Finset.singleton_biUnion, Finset.mem_union, hM_empty,
      Finset.notMem_empty, false_or, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, hadj⟩ | ⟨rfl, _⟩)
      · exact Or.inl rfl
      · exact (hnoB hadj).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, hA⟩
      · exact Or.inr (Or.inr ⟨rfl, hC⟩)
  have hcomm_partBC : ∀ w ∈ partBC, commonNeighbors G x w = {singB, singC} := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hnoM, hnoA, hB, hC⟩
    have hM_empty : mainBlock.filter (G.Adj w) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnoM
    ext u
    rw [commonNeighbors_eq_biUnion_blocks, hblocks]
    simp only [Finset.biUnion_insert, Finset.singleton_biUnion, Finset.mem_union, hM_empty,
      Finset.notMem_empty, false_or, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro (⟨rfl, hadj⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact (hnoA hadj).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inr (Or.inl ⟨rfl, hB⟩)
      · exact Or.inr (Or.inr ⟨rfl, hC⟩)
  have hAB_le : partAB.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
    by_contra hne
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hu).1 with ⟨_, hux, _, hu_comm⟩
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hv).1 with ⟨_, hvx, _, _⟩
    exact hflat.commonNeighbors_ne_of_ne hux hvx hne hu_comm
      ((hcomm_partAB u hu).trans (hcomm_partAB v hv).symm)
  have hAC_le : partAC.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
    by_contra hne
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hu).1 with ⟨_, hux, _, hu_comm⟩
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hv).1 with ⟨_, hvx, _, _⟩
    exact hflat.commonNeighbors_ne_of_ne hux hvx hne hu_comm
      ((hcomm_partAC u hu).trans (hcomm_partAC v hv).symm)
  have hBC_le : partBC.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
    by_contra hne
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hu).1 with ⟨_, hux, _, hu_comm⟩
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hv).1 with ⟨_, hvx, _, _⟩
    exact hflat.commonNeighbors_ne_of_ne hux hvx hne hu_comm
      ((hcomm_partBC u hu).trans (hcomm_partBC v hv).symm)
  -- Partition identities and pair-touch parity via `four_indicator_partition_cards`.
  let touchMain := (distTwo G x).filter tMain
  obtain ⟨hcount_touchMain_raw, hcount_tA, hcount_tB, hcount_tC, hcount_distTwo_raw,
      hpair_AB_card, hpair_AC_card, hpair_BC_card⟩ :=
    four_indicator_partition_cards (distTwo G x) tMain tA tB tC htouch_two_or_four
  have hcount_touchMain :
      touchMain.card = partMA.card + partMB.card + partMC.card + partAll.card :=
    hcount_touchMain_raw
  have hcount_distTwo :
      (distTwo G x).card =
        partMA.card + partMB.card + partMC.card + partAB.card + partAC.card + partBC.card +
          partAll.card :=
    hcount_distTwo_raw
  have hcount_A :
      ((distTwo G x).filter (G.Adj singA)).card =
        partMA.card + partAB.card + partAC.card + partAll.card := by
    have hfilt : (distTwo G x).filter (G.Adj singA) = (distTwo G x).filter tA := by
      ext w; simp [tA, G.adj_comm]
    rw [hfilt]
    exact hcount_tA
  have hcount_B :
      ((distTwo G x).filter (G.Adj singB)).card =
        partMB.card + partAB.card + partBC.card + partAll.card := by
    have hfilt : (distTwo G x).filter (G.Adj singB) = (distTwo G x).filter tB := by
      ext w; simp [tB, G.adj_comm]
    rw [hfilt]
    exact hcount_tB
  have hcount_C :
      ((distTwo G x).filter (G.Adj singC)).card =
        partMC.card + partAC.card + partBC.card + partAll.card := by
    have hfilt : (distTwo G x).filter (G.Adj singC) = (distTwo G x).filter tC := by
      ext w; simp [tC, G.adj_comm]
    rw [hfilt]
    exact hcount_tC
  have hparAB : Even (1 + (partAB.card + partAll.card)) := by
    have hp := hflat.block_pair_touch_even heul hsingA_mem hsingB_mem
    have hfilt :
        (distTwo G x).filter (fun w =>
          (({singA} : Finset V).filter (G.Adj w)).Nonempty ∧
          (({singB} : Finset V).filter (G.Adj w)).Nonempty) =
        (distTwo G x).filter (fun w => tA w ∧ tB w) := by
      ext w
      simp only [Finset.mem_filter, nonempty_filter_singleton_iff, tA, tB]
    rwa [hfilt, hpair_AB_card] at hp
  have hparAC : Even (1 + (partAC.card + partAll.card)) := by
    have hp := hflat.block_pair_touch_even heul hsingA_mem hsingC_mem
    have hfilt :
        (distTwo G x).filter (fun w =>
          (({singA} : Finset V).filter (G.Adj w)).Nonempty ∧
          (({singC} : Finset V).filter (G.Adj w)).Nonempty) =
        (distTwo G x).filter (fun w => tA w ∧ tC w) := by
      ext w
      simp only [Finset.mem_filter, nonempty_filter_singleton_iff, tA, tC]
    rwa [hfilt, hpair_AC_card] at hp
  have hparBC : Even (1 + (partBC.card + partAll.card)) := by
    have hp := hflat.block_pair_touch_even heul hsingB_mem hsingC_mem
    have hfilt :
        (distTwo G x).filter (fun w =>
          (({singB} : Finset V).filter (G.Adj w)).Nonempty ∧
          (({singC} : Finset V).filter (G.Adj w)).Nonempty) =
        (distTwo G x).filter (fun w => tB w ∧ tC w) := by
      ext w
      simp only [Finset.mem_filter, nonempty_filter_singleton_iff, tB, tC]
    rwa [hfilt, hpair_BC_card] at hp
  -- All three singleton-pair classes must have size `1` (otherwise every `w ∈ distTwo G x` touches `mainBlock`).
  have hAB_eq_one : partAB.card = 1 := by
    by_contra hne
    have hAB0 : partAB.card = 0 := by omega
    have hAC0 : partAC.card = 0 := by
      rcases hparAB with ⟨a, ha⟩; rcases hparAC with ⟨b, hb⟩; omega
    have hBC0 : partBC.card = 0 := by
      rcases hparAB with ⟨a, ha⟩; rcases hparBC with ⟨b, hb⟩; omega
    have htouch_eq_all : touchMain = distTwo G x :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hall_touch : ∀ w ∈ distTwo G x, (mainBlock.filter (G.Adj w)).Nonempty := by
      intro w hw
      rw [← htouch_eq_all] at hw
      exact (Finset.mem_filter.mp hw).2
    exact not_odd_of_even_nat
      (hflat.even_card_of_all_distTwo_touch_block hconn heul hmain_mem hall_touch).2.2 hodd
  have hAC_eq_one : partAC.card = 1 := by
    rcases hparAB with ⟨a, ha⟩; rcases hparAC with ⟨b, hb⟩; omega
  have hBC_eq_one : partBC.card = 1 := by
    rcases hparAB with ⟨a, ha⟩; rcases hparBC with ⟨b, hb⟩; omega
  have htouchMain_eq : touchMain.card + 2 * partAll.card = 15 := by omega
  have hdistTwo_eq : (distTwo G x).card + 2 * partAll.card = 18 := by omega
  -- Prove `partAll.card = 0` from the `5`-vertex odd-square classification (`K_5` or bowtie).
  have hFcard : Fintype.card mainBlock = 5 := by rw [Fintype.card_coe, hmainCard]
  have hmain_sub : mainBlock ⊆ G.neighborFinset x := localBlocks_subset_neighborFinset hmain_mem
  have hpartAll_zero : partAll.card = 0 := by
    rcases oddSquareGraph_card_five_classification hFcard hoddSq with hcomp | ⟨center, hbowtie⟩
    · -- Complete `K_5` case: every vertex in `mainBlock` sends `3` edges to `distTwo G x`, and
      -- every distance-two vertex meets `mainBlock` in at most `1` vertex.
      have hedge_out : ∀ u ∈ mainBlock, ((distTwo G x).filter (G.Adj u)).card = 3 := by
        intro u huM
        have hu_nbr : u ∈ G.neighborFinset x := hmain_sub huM
        have hdeg_u : (G.neighborFinset u).card = 8 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
        have hfilt : (G.neighborFinset x).filter (G.Adj u) = mainBlock.erase u := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hv, huv⟩
            exact ⟨huv.ne.symm, hclosed u huM v hv huv⟩
          · rintro ⟨hvu, hvM⟩
            exact ⟨hmain_sub hvM, hcomp ⟨u, huM⟩ ⟨v, hvM⟩ (fun h => hvu (congr_arg Subtype.val h).symm)⟩
        have hsplit := neighborFinset_card_split hu_nbr
        rw [hdeg_u, hfilt, Finset.card_erase_of_mem huM, hmainCard] at hsplit
        omega
      have hcard_le_one : ∀ w ∈ distTwo G x, (mainBlock.filter (G.Adj w)).card ≤ 1 := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨_, hwx, hxw, _⟩
        have hT := hflat.localBlock_nonBipartite_isTripleOddSubset hwx hxw hmain_mem hclosed
        have hle := tripleOddSubset_complete_card_le_one
          (by omega : 3 ≤ Fintype.card mainBlock) (by rw [hFcard]; exact ⟨2, rfl⟩)
          (fun u => G.loopless.irrefl u.1) hcomp hT
        rwa [card_univ_filter_coe mainBlock (G.Adj w)] at hle
      have hsum_edges : (∑ w ∈ distTwo G x, (mainBlock.filter (G.Adj w)).card) = 15 := by
        rw [sum_filter_adj_comm mainBlock (distTwo G x)]
        calc ∑ u ∈ mainBlock, ((distTwo G x).filter (G.Adj u)).card
            = ∑ _u ∈ mainBlock, 3 := Finset.sum_congr rfl fun u hu => hedge_out u hu
          _ = 15 := by simp [hmainCard]
      have hsum_touch : (∑ w ∈ distTwo G x, (mainBlock.filter (G.Adj w)).card) = touchMain.card := by
        calc ∑ w ∈ distTwo G x, (mainBlock.filter (G.Adj w)).card
            = ∑ w ∈ distTwo G x, if tMain w then 1 else 0 := by
              refine Finset.sum_congr rfl fun w hw => ?_
              by_cases h : tMain w
              · rw [ite_eq_left h]
                have hpos := Finset.card_pos.mpr h
                have hle := hcard_le_one w hw
                omega
              · rw [ite_eq_right h, Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
          _ = touchMain.card := by rw [← Finset.card_filter]
      omega
    · -- Bowtie case: total edges to `distTwo G x` is `3 + 4 * 5 = 23`, and `|tripleTouch| ≤ 4`.
      have hcenter_out : ((distTwo G x).filter (G.Adj center.1)).card = 3 := by
        have hc_nbr : center.1 ∈ G.neighborFinset x := hmain_sub center.2
        have hdeg_c : (G.neighborFinset center.1).card = 8 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hreg center.1]
        have hfilt : (G.neighborFinset x).filter (G.Adj center.1) = mainBlock.erase center.1 := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hv, hcv⟩
            exact ⟨hcv.ne.symm, hclosed center.1 center.2 v hv hcv⟩
          · rintro ⟨hvc, hvM⟩
            exact ⟨hmain_sub hvM, hbowtie.2.2.1 ⟨v, hvM⟩ (fun h => hvc (congr_arg Subtype.val h))⟩
        have hsplit := neighborFinset_card_split hc_nbr
        rw [hdeg_c, hfilt, Finset.card_erase_of_mem center.2, hmainCard] at hsplit
        omega
      have hleaf_out : ∀ u ∈ mainBlock.erase center.1, ((distTwo G x).filter (G.Adj u)).card = 5 := by
        intro u hu
        rcases Finset.mem_erase.mp hu with ⟨huc, huM⟩
        have hu_nbr : u ∈ G.neighborFinset x := hmain_sub huM
        have hdeg_u : (G.neighborFinset u).card = 8 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
        have hfilt : (G.neighborFinset x).filter (G.Adj u) = mainBlock.filter (G.Adj u) := by
          ext v
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨hv, huv⟩ => ⟨hclosed u huM v hv huv, huv⟩,
            fun ⟨hv, huv⟩ => ⟨hmain_sub hv, huv⟩⟩
        have hdeg_in : (mainBlock.filter (G.Adj u)).card = 2 := by
          rw [← card_univ_filter_coe mainBlock (G.Adj u)]
          exact hbowtie.2.2.2 ⟨u, huM⟩ (fun h => huc (congr_arg Subtype.val h))
        have hsplit := neighborFinset_card_split hu_nbr
        rw [hdeg_u, hfilt, hdeg_in] at hsplit
        omega
      have hsum_edges : (∑ w ∈ distTwo G x, (mainBlock.filter (G.Adj w)).card) = 23 := by
        rw [sum_filter_adj_comm mainBlock (distTwo G x), ← Finset.add_sum_erase _ _ center.2,
          hcenter_out]
        have hleaves_sum :
            (∑ u ∈ mainBlock.erase center.1, ((distTwo G x).filter (G.Adj u)).card) = 20 := by
          calc ∑ u ∈ mainBlock.erase center.1, ((distTwo G x).filter (G.Adj u)).card
              = ∑ _u ∈ mainBlock.erase center.1, 5 :=
                Finset.sum_congr rfl fun u hu => hleaf_out u hu
            _ = (mainBlock.erase center.1).card * 5 := by simp
            _ = 20 := by rw [Finset.card_erase_of_mem center.2, hmainCard]
        omega
      let tripleTouch := (distTwo G x).filter (fun w => (mainBlock.filter (G.Adj w)).card = 3)
      let singleTouch := (distTwo G x).filter (fun w => (mainBlock.filter (G.Adj w)).card = 1)
      have hdisj_ts : Disjoint tripleTouch singleTouch := by
        refine Finset.disjoint_left.mpr fun w h3 h1 => ?_
        have := (Finset.mem_filter.mp h3).2
        have := (Finset.mem_filter.mp h1).2
        omega
      have hunion_ts : tripleTouch ∪ singleTouch = touchMain := by
        ext w
        simp only [tripleTouch, singleTouch, touchMain, tMain, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hw, h3⟩ | ⟨hw, h1⟩)
          · exact ⟨hw, Finset.card_pos.mp (by omega)⟩
          · exact ⟨hw, Finset.card_pos.mp (by omega)⟩
        · rintro ⟨hw, hne⟩
          rcases Finset.mem_filter.mp hw with ⟨_, hwx, hxw, _⟩
          have hT := hflat.localBlock_nonBipartite_isTripleOddSubset hwx hxw hmain_mem hclosed
          have hb := bowtie_tripleOddSubset_spec hFcard hbowtie hT
          rw [card_univ_filter_coe mainBlock (G.Adj w)] at hb
          have hpos := Finset.card_pos.mpr hne
          rcases hb with h0 | h1 | ⟨h3, _⟩
          · omega
          · exact Or.inr ⟨hw, h1⟩
          · exact Or.inl ⟨hw, h3⟩
      have hcard_ts : tripleTouch.card + singleTouch.card = touchMain.card := by
        rw [← Finset.card_union_of_disjoint hdisj_ts, hunion_ts]
      have hsum_ts :
          (∑ w ∈ distTwo G x, (mainBlock.filter (G.Adj w)).card) =
            3 * tripleTouch.card + singleTouch.card := by
        have hzero_outside :
            ∀ w ∈ distTwo G x, w ∉ touchMain → (mainBlock.filter (G.Adj w)).card = 0 := by
          intro w hw hnot
          have hnot_ne : ¬ tMain w := fun h => hnot (Finset.mem_filter.mpr ⟨hw, h⟩)
          rw [Finset.not_nonempty_iff_eq_empty.mp hnot_ne, Finset.card_empty]
        have hsub_touch : touchMain ⊆ distTwo G x := Finset.filter_subset tMain (distTwo G x)
        rw [← Finset.sum_subset hsub_touch hzero_outside, ← hunion_ts, Finset.sum_union hdisj_ts]
        have h3sum : (∑ w ∈ tripleTouch, (mainBlock.filter (G.Adj w)).card) = 3 * tripleTouch.card := by
          calc ∑ w ∈ tripleTouch, (mainBlock.filter (G.Adj w)).card
              = ∑ _w ∈ tripleTouch, 3 :=
                Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2
            _ = 3 * tripleTouch.card := by simp [mul_comm]
        have h1sum : (∑ w ∈ singleTouch, (mainBlock.filter (G.Adj w)).card) = singleTouch.card := by
          calc ∑ w ∈ singleTouch, (mainBlock.filter (G.Adj w)).card
              = ∑ _w ∈ singleTouch, 1 :=
                Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2
            _ = singleTouch.card := by simp
        rw [h3sum, h1sum]
      have htriple_le : tripleTouch.card ≤ 4 :=
        degreeEight_fiveBlock_bowtie_triple_le_four hflat hreg hblocks hmainCard
          hsAB hsAC hsBC hclosed hbowtie
      omega
  have hdistCard : (distTwo G x).card = 18 := by omega
  obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp (by omega : 0 < partAB.card)
  exact degreeEight_fiveBlock_disjoint_triangles_false hflat hreg hcardLe hblocks
    hsAB hsAC hsBC hdistCard (Finset.mem_filter.mp hz_mem).1 (hcomm_partAB z hz_mem)

end FourLocalBlocksFiveOne

section DegreeEightElimination

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No connected `8`-regular flat co-Eulerian graph of odd order at most `27` can have a vertex
with four canonical local blocks. -/
theorem degreeEight_not_four_localBlocks
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G) (heul : IsEulerian G)
    (hodd : Odd (Fintype.card V)) (hreg : G.IsRegularOfDegree 8)
    (hcardLe : Fintype.card V ≤ 27) (x : V) (hcnt : localBlockCount G x = 4) :
    False := by
  have hdeg_x : (G.neighborFinset x).card = 8 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
  let bigBlocks := (localBlocks G x).filter (fun P => 1 < P.card)
  let singBlocks := (localBlocks G x).filter (fun P => P.card = 1)
  have hdisj_bs : Disjoint bigBlocks singBlocks := by
    refine Finset.disjoint_left.mpr fun P hbig hsing => ?_
    have := (Finset.mem_filter.mp hbig).2
    have := (Finset.mem_filter.mp hsing).2
    omega
  have hunion_bs : bigBlocks ∪ singBlocks = localBlocks G x := by
    ext P
    simp only [bigBlocks, singBlocks, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hP, _⟩ | ⟨hP, _⟩) <;> exact hP
    · intro hP
      rcases hflat.localBlocks_odd_card hP with ⟨k, hk⟩
      by_cases hk0 : k = 0
      · exact Or.inr ⟨hP, by omega⟩
      · exact Or.inl ⟨hP, by omega⟩
  have hcard_bs : bigBlocks.card + singBlocks.card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj_bs, hunion_bs]
    exact hcnt
  have hsum_bs : (∑ P ∈ bigBlocks, P.card) + (∑ P ∈ singBlocks, P.card) = 8 := by
    rw [← Finset.sum_union hdisj_bs, hunion_bs, sum_card_localBlocks, hdeg_x]
  have hsing_sum : (∑ P ∈ singBlocks, P.card) = singBlocks.card := by
    calc ∑ P ∈ singBlocks, P.card
        = ∑ _P ∈ singBlocks, 1 := Finset.sum_congr rfl fun P hP => (Finset.mem_filter.mp hP).2
      _ = singBlocks.card := by simp
  have hbig_lb : 3 * bigBlocks.card ≤ ∑ P ∈ bigBlocks, P.card := by
    calc 3 * bigBlocks.card
        = ∑ _P ∈ bigBlocks, 3 := by simp [mul_comm]
      _ ≤ ∑ P ∈ bigBlocks, P.card := by
          refine Finset.sum_le_sum fun P hP => ?_
          have hPmem : P ∈ localBlocks G x := (Finset.mem_filter.mp hP).1
          have hgt : 1 < P.card := (Finset.mem_filter.mp hP).2
          rcases hflat.localBlocks_odd_card hPmem with ⟨k, hk⟩
          omega
  have hbig_pos : 0 < bigBlocks.card := by
    by_contra h0
    have hempty : bigBlocks = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty, Finset.sum_empty, hsing_sum] at hsum_bs
    omega
  have hbig_cases : bigBlocks.card = 1 ∨ bigBlocks.card = 2 := by omega
  rcases hbig_cases with hbig1 | hbig2
  · -- `{5, 1, 1, 1}` block size profile.
    obtain ⟨mainBlock, hbig_eq⟩ := Finset.card_eq_one.mp hbig1
    have hsing3 : singBlocks.card = 3 := by omega
    obtain ⟨blkA, blkB, blkC, hAB_blk, hAC_blk, hBC_blk, hsing_eq⟩ := card_eq_three_decomp hsing3
    have hblkA_card : blkA.card = 1 :=
      (Finset.mem_filter.mp (by rw [hsing_eq]; exact Finset.mem_insert_self _ _ : blkA ∈ singBlocks)).2
    have hblkB_card : blkB.card = 1 :=
      (Finset.mem_filter.mp
        (by rw [hsing_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) :
          blkB ∈ singBlocks)).2
    have hblkC_card : blkC.card = 1 :=
      (Finset.mem_filter.mp
        (by rw [hsing_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) :
          blkC ∈ singBlocks)).2
    obtain ⟨singA, rfl⟩ := Finset.card_eq_one.mp hblkA_card
    obtain ⟨singB, rfl⟩ := Finset.card_eq_one.mp hblkB_card
    obtain ⟨singC, rfl⟩ := Finset.card_eq_one.mp hblkC_card
    have hsAB : singA ≠ singB := fun h => hAB_blk (by rw [h])
    have hsAC : singA ≠ singC := fun h => hAC_blk (by rw [h])
    have hsBC : singB ≠ singC := fun h => hBC_blk (by rw [h])
    have hmainCard : mainBlock.card = 5 := by
      rw [hbig_eq, Finset.sum_singleton, hsing_sum] at hsum_bs
      omega
    have hblocks_eq : localBlocks G x = {mainBlock, {singA}, {singB}, {singC}} := by
      rw [← hunion_bs, hbig_eq, hsing_eq, Finset.singleton_union]
    exact degreeEight_not_five_one_one_one hconn hflat heul hodd hreg hcardLe
      hblocks_eq hmainCard hsAB hsAC hsBC
  · -- `{3, 3, 1, 1}` block size profile.
    obtain ⟨firstBlock, secondBlock, hFS_ne, hbig_eq⟩ := Finset.card_eq_two.mp hbig2
    have hsing2 : singBlocks.card = 2 := by omega
    obtain ⟨blkA, blkB, hAB_blk, hsing_eq⟩ := Finset.card_eq_two.mp hsing2
    have hblkA_card : blkA.card = 1 :=
      (Finset.mem_filter.mp (by rw [hsing_eq]; exact Finset.mem_insert_self _ _ : blkA ∈ singBlocks)).2
    have hblkB_card : blkB.card = 1 :=
      (Finset.mem_filter.mp
        (by rw [hsing_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) :
          blkB ∈ singBlocks)).2
    obtain ⟨firstSing, rfl⟩ := Finset.card_eq_one.mp hblkA_card
    obtain ⟨secondSing, rfl⟩ := Finset.card_eq_one.mp hblkB_card
    have hsingNe : firstSing ≠ secondSing := fun h => hAB_blk (by rw [h])
    have hfirst_mem_big : firstBlock ∈ bigBlocks := by
      rw [hbig_eq]; exact Finset.mem_insert_self _ _
    have hsecond_mem_big : secondBlock ∈ bigBlocks := by
      rw [hbig_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hfirst_ge3 : 3 ≤ firstBlock.card := by
      have hgt := (Finset.mem_filter.mp hfirst_mem_big).2
      rcases hflat.localBlocks_odd_card (Finset.mem_filter.mp hfirst_mem_big).1 with ⟨k, hk⟩
      omega
    have hsecond_ge3 : 3 ≤ secondBlock.card := by
      have hgt := (Finset.mem_filter.mp hsecond_mem_big).2
      rcases hflat.localBlocks_odd_card (Finset.mem_filter.mp hsecond_mem_big).1 with ⟨k, hk⟩
      omega
    have hsum_big : firstBlock.card + secondBlock.card = 6 := by
      rw [hbig_eq, Finset.sum_pair hFS_ne, hsing_sum] at hsum_bs
      omega
    have hfirstCard : firstBlock.card = 3 := by omega
    have hsecondCard : secondBlock.card = 3 := by omega
    have hblocks_eq : localBlocks G x = {firstBlock, secondBlock, {firstSing}, {secondSing}} := by
      rw [← hunion_bs, hbig_eq, hsing_eq, Finset.insert_union, Finset.singleton_union]
    exact degreeEight_not_three_three_one_one hflat hreg hcardLe
      hblocks_eq hfirstCard hsecondCard hFS_ne hsingNe

/-- No connected `8`-regular flat co-Eulerian graph of odd order `3 ≤ |V| < 29` exists. -/
theorem degreeEight_no_odd_order_lt_twenty_nine
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G)
    (hodd : Odd (Fintype.card V)) (hcard : 3 ≤ Fintype.card V)
    (hcardLt : Fintype.card V < 29) (hreg : G.IsRegularOfDegree 8) :
    False := by
  have hcardLe : Fintype.card V ≤ 27 := by
    rcases hodd with ⟨m, hm⟩
    omega
  have heul : IsEulerian G :=
    (hflat.odd_order_eulerian_and_four_dvd hconn hodd hcard hreg).1
  have hrankEven : Even (Module.finrank (ZMod 2) (colSpace G)) := adjMatrixZ2_even_rank G
  have hrankTwo : 2 * Module.finrank (ZMod 2) (colSpace G) ≤ Fintype.card V :=
    adjMatrixZ2_two_mul_rank_le G heul hflat.1
  have hrankLe : Module.finrank (ZMod 2) (colSpace G) ≤ 12 := by
    rcases hrankEven with ⟨k, hk⟩
    omega
  let root : V := hconn.nonempty.some
  have hfour : 4 ≤ localBlockCount G root :=
    hflat.four_le_localBlockCount_of_odd_card hconn hodd hcard root
  have hevenCnt : Even (localBlockCount G root) := hflat.even_localBlockCount (heul root)
  have hrankLb : 8 + localBlockCount G root - 2 ≤ Module.finrank (ZMod 2) (colSpace G) :=
    hflat.rank_ge_deg_add_localBlockCount_sub_two hconn heul hreg (by decide) root
  have hcases : localBlockCount G root = 4 ∨ localBlockCount G root = 6 := by
    rcases hevenCnt with ⟨k, hk⟩
    omega
  rcases hcases with hcnt4 | hcnt6
  · exact degreeEight_not_four_localBlocks hconn hflat heul hodd hreg hcardLe root hcnt4
  · exact degreeEight_not_six_localBlocks hconn hflat heul hreg hcardLe hrankLe root hcnt6

end DegreeEightElimination

end FlatCoEulerianGraphs
