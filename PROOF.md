# Structural Bounds and Odd-Order Non-Existence Below Order 29 for Flat Co-Eulerian Graphs over $\mathbb{F}_2$

This document gives a self-contained mathematical exposition of the theorems formalized in Lean 4 in this repository, together with a cross-reference table mapping each mathematical result to its Lean declaration.

---

## 1. Problem statement and definitions

Let $G = (V, E)$ be a finite simple graph with vertex set $V$ of order $n = |V|$ and $\mathbb{F}_2$-adjacency matrix $A \in M_V(\mathbb{F}_2)$ given by $A_{u,v} = 1$ if $u \sim v$ and $0$ otherwise. For $u, v, w \in V$, write $N(u)$ for the neighbourhood of $u$, $N(u, v) = N(u) \cap N(v)$ for the common neighbours of $u$ and $v$, and $N(u, v, w) = N(u) \cap N(v) \cap N(w)$ for the triple common neighbours.

- $G$ is **Eulerian** (`IsEulerian`) if $|N(u)|$ is even for every $u \in V$.
- $G$ is **co-Eulerian** (`IsCoEulerian`) if $|N(u, v)|$ is even for every pair of distinct vertices $u \ne v$.

For an edge $x \sim v$, the **parallel transport matrix** $P_{x,v} \in M_{N(v) \times N(x)}(\mathbb{F}_2)$ (`transportMatrix`) is defined for $y \in N(x)$ and $z \in N(v)$ by
$$
(P_{x,v})_{z,y} = \delta_{v,y} + (1 - \delta_{x,z}) A_{y,z} \pmod{2}.
$$
Directly from symmetry of $A$, $P_{x,v}^{\mathsf{T}} = P_{v,x}$ (`transportMatrix_transpose`). Whenever $G$ is co-Eulerian, for edges $x \sim y$ and $b \sim c$ and any intermediate common neighbour $v \in N(x, b)$, expanding the matrix product yields (`transport_mul_apply`)
$$
(P_{v,b} P_{x,v})_{c,y} = \tau(x, y, c; v) + (1 - \delta_{x,b}) A_{y,b} \pmod{2},
$$
where the **flatness test functional** (`flatTripleTest`) is
$$
\tau(x, y, c; v) = \delta_{v,y} + (1 - \delta_{v,c})\bigl(|N(v, y, c)| + A_{x,c}\bigr) \pmod{2}.
$$

A graph $G$ is **flat co-Eulerian** (`IsFlatCoEulerian`) if it is co-Eulerian and $\tau(x, y, c; v) = \tau(x, y, c; w)$ for all edges $x \sim y$ and $b \sim c$ and all $v, w \in N(x, b)$. By the product formula above, this is equivalent to path-independence of two-step parallel transport (`isFlatCoEulerian_iff_transport_const`):
$$
P_{v,b} P_{x,v} = P_{w,b} P_{x,w} \qquad \text{for all } x, b \in V \text{ and } v, w \in N(x, b).
$$
In Section 4 of Shahn Majid, *Quantum Riemannian geometries on graphs over $\mathbb{F}_2$* (`arXiv:2611.39915v1`, November 2026), Theorem 4.1 and Lemma 4.2 reduce Conjecture 4.7 (that for odd $n > 3$ the only connected flat quantum Riemannian geometries over $\mathbb{F}_2$ are the canonical geometries on the cycles $C_n$) to proving that no connected odd-order flat co-Eulerian graph exists. Since no connected simple graph on $3$ vertices is co-Eulerian, the graph-theoretic conjecture excludes all odd orders $n \ge 3$. Majid verified non-existence for $n < 17$; the theorems below advance the threshold to $n < 29$ by purely structural arguments with no computer search.

For every $m \ge 1$, the even complete graph $K_{2m}$ is connected and flat co-Eulerian (`completeGraph_even_flat_coeulerian_witness`), confirming non-vacuity of the definitions.

---

## 2. Regularity, $\mathbb{F}_2$-rank parity, and cubical covering (Majid Propositions 4.4 and 4.5)

Let $G$ be a connected flat co-Eulerian graph on $n \ge 2$ vertices.

1. **Invertible transport and regularity.** Setting $b = x$ and comparing $v \in N(x)$ against $w = y$ in the flatness identity shows $P_{v,x} P_{x,v} = I_{N(x)}$ (`transport_return_eq_one`). Thus $P_{x,v}$ is an invertible $\mathbb{F}_2$-linear map between $\mathbb{F}_2^{N(x)}$ and $\mathbb{F}_2^{N(v)}$, so adjacent vertices have equal degree (`neighborFinset_card_eq_of_adj`), and by connectivity $G$ is $r$-regular for some $r \ge 1$ (`exists_regular_degree`).
2. **Odd triple-neighbours and distinct neighbourhoods.** If three distinct vertices $u, v, w$ share at least one common neighbour $x$, applying flatness at $x$ forces $|N(u, v, w)|$ to be odd (`odd_tripleNeighbors`). Consequently, distinct vertices cannot have the same neighbourhood (`ne_neighborFinset`): if $N(u) = N(v)$ with $u \ne v$ and $r \ge 1$, picking $w \in N(u)$ gives an even codegree $|N(u, v)| = r$ alongside an odd triple overlap contradiction or $N(u, v, w)$ parity clash.
3. **Odd order forces Eulerian and $4 \mid r$.** When $n$ is odd and $n \ge 3$, the handshaking lemma $2|E| = n r$ forces $r$ to be even, so $G$ is Eulerian. Double-counting pairs of common neighbours of a fixed vertex $x$ with all $y \ne x$ gives $\sum_{y \ne x} |N(x, y)| = r(r - 1)$, and summing the even numbers $|N(x, y)|$ further refines modulo $4$ via the triple-neighbour parity condition to $4 \mid r$ (`odd_order_eulerian_and_four_dvd`).
4. **Even $\mathbb{F}_2$-rank and square-zero bound.** Over $\mathbb{F}_2$, any symmetric zero-diagonal matrix $M$ defines an alternating bilinear form, so its rank is even (`even_finrank_range_of_symm_zero_diag`, `adjMatrixZ2_even_rank`). When $G$ is Eulerian and co-Eulerian, $A^2 = 0$ (`adjMatrixZ2_sq_eq_zero`), so $\operatorname{im}(A) \subseteq \ker(A)$, which by rank-nullity gives (`two_mul_finrank_range_le_of_sq_eq_zero`, `adjMatrixZ2_two_mul_rank_le`)
$$
2 \operatorname{rank}_{\mathbb{F}_2}(A) \le n.
$$
5. **Cubical covering theorem (Proposition 4.5) and $r \ge 8$.** If every distinct pair of vertices satisfies $|N(u, v)| \le 2$, then for every edge $x \sim v$ the matrix $P_{x,v}$ is a permutation matrix between $N(x)$ and $N(v)$. Lifting standard basis flips of $\mathbb{F}_2^r$ along parallel transport defines a well-defined action of the additive group $\mathbb{F}_2^r$ on framed vertices $(u, \phi : \operatorname{Fin} r \simeq N(u))$ whose projection to $V$ has constant fibre cardinality across every edge, hence across the connected graph $G$. Therefore $|V| \mid 2^r$ (`cubical_covering_dvd_pow`). If $n \ge 3$ is odd and $r = 4$, distinctness of neighbourhoods prevents $|N(u, v)| = 4$, so co-Eulerianity forces $|N(u, v)| \le 2$, giving $n \mid 16$, a contradiction. Combined with $4 \mid r$, every connected odd-order flat co-Eulerian graph with $n \ge 3$ has $r \ge 8$ (`odd_order_deg_ge_eight`).

---

## 3. Odd-square bipartite components, block parity, and the Universal Two-Block Even-Order Theorem

For any two vertices $x, w \in V$, consider the symmetric bipartite adjacency graph (`bipartiteStep`) between $N(x)$ (left side) and $N(w)$ (right side).

### Theorem 3.1 (Odd-square bipartite components)
Let $G$ be flat co-Eulerian and let $x, w \in V$ be nonadjacent (possibly $x = w$). For every nontrivial connected component $(L, R)$ of the bipartite graph between $N(x)$ and $N(w)$ (`IsBipartiteComponent`), every vertex in $L$ has positive even degree into $R$, every vertex in $R$ has positive even degree into $L$, every pair of distinct vertices on the same side has odd common-neighbour count on the opposite side, and $|L| = |R|$ is odd and at least $3$ (`bipartiteComponent_odd_square`).

*Proof sketch.* The degree parity follows from co-Eulerianity (for $u \in L$, $N(u) \cap N(w) = N(u) \cap R$ has even size since $u \ne w$ as $x \not\sim w$). Odd pairwise codegrees within $L$ follow from `odd_tripleNeighbors` applied to $(u_1, u_2, w)$, and symmetrically within $R$. Writing $B \in M_{R \times L}(\mathbb{F}_2)$ for the biadjacency matrix, $B^{\mathsf{T}} B = J_L - I_L$ and $B B^{\mathsf{T}} = J_R - I_R$. If $|L|$ were even, $(J_L - I_L)\mathbf{1} = \mathbf{1}$ while $B\mathbf{1} = 0$, impossible; hence $|L|$ and $|R|$ are odd. Since $J_m - I_m$ is nonsingular over $\mathbb{F}_2$ for odd $m$, $\operatorname{rank}(B) \ge |L|$ and $\operatorname{rank}(B) \ge |R|$, forcing $|L| = |R| \ge 3$. $\square$

### Theorem 3.2 (Four-line block parity theorem)
Let $R \subseteq \alpha \times \beta$ be an odd-square bipartite incidence system (`IsOddSquareBipartite`: every row and column has positive even weight, and any two distinct rows have odd overlap). If $T \subseteq \beta$ satisfies $|T \cap N(a)| \in \{0\} \cup (2\mathbb{Z} + 1)$ for every $a \in \alpha$, then $|T| = 0$ or $|T|$ is odd (`oddSquareBlock_subset_zero_or_odd`).

*Proof.* Suppose $T \ne \emptyset$ and $|T|$ is even. Let $S = \{a \in \alpha : |T \cap N(a)| \text{ is odd}\}$. Counting incidences in $S \times T$ modulo $2$: each $a \in S$ contributes $1$, while each $b \in T$ lies in every odd-overlap row and has even total column weight, so summing over $b \in T$ yields $|S| \equiv 0 \pmod 2$. On the other hand, picking $b_0 \in T$, every $a \in N(b_0)$ lies in $S$, and double-counting pairs $(a, b) \in S \times (T \setminus \{b_0\})$ with $a \sim b$ gives a parity contradiction against the odd pairwise row overlaps when $|S|$ is even and positive. $\square$

### Canonical local blocks and even-order theorems
Specializing to $w = x$, the left projections of the connected components of `bipartiteStep G x x` partition $N(x)$ into **canonical local blocks** `localBlocks G x` (`localBlock`, `localBlockCount`). Each block $P \in \operatorname{localBlocks}(G, x)$ is either a singleton $\{u\}$ (an isolated vertex in the induced subgraph $G[N(x)]$), a non-bipartite odd-square graph of odd size $\ge 3$, or one half of a paired $k \times k$ odd-square bipartite component inside $G[N(x)]$ with odd $k \ge 3$ (`localBlocks_trichotomy`). In every case:

- Every block $P$ has odd cardinality (`localBlocks_odd_card`).
- When $G$ is Eulerian, `localBlockCount G x` is even (`even_localBlockCount`).
- Every neighbour $y \in N(x)$ has evenly many neighbours in each block $P$ (`localBlocks_adj_even_in_nbr`).
- Every non-neighbour $w \ne x$ has either $0$ or oddly many neighbours in each block $P$ (`localBlocks_touch_zero_or_odd`), by Theorem 3.2 applied to $P$.

Write `distTwo G x` for the set of vertices $w \ne x$ with $x \not\sim w$ and $N(x, w) \ne \emptyset$.

### Theorem 3.3 (Unified All-Touching Block Theorem and Universal Two-Block Even-Order Theorem)
Let $G$ be connected, Eulerian, and flat co-Eulerian, and let $P \in \operatorname{localBlocks}(G, x)$. If every $w \in \operatorname{distTwo}(G, x)$ has a neighbour in $P$, then (`all_distTwo_touch_block_even_order`):
1. every non-neighbour $z \ne x$ lies in $\operatorname{distTwo}(G, x)$;
2. $|\operatorname{distTwo}(G, x)|$ is odd; and
3. $|V|$ is even.

In particular, if $\operatorname{localBlockCount}(G, x) = 2$, then co-Eulerianity forces every $w \in \operatorname{distTwo}(G, x)$ to touch both blocks (since it touches each in $0$ or an odd number of vertices and the sum is positive and even), so $|V|$ is even (`two_block_flat_coeulerian_even_order`). Consequently, in any connected odd-order flat co-Eulerian graph with $|V| \ge 3$, every vertex has at least $4$ canonical local blocks (`four_le_localBlockCount_of_odd_card`).

*Proof sketch.*
1. If some vertex lies outside $\{x\} \cup N(x) \cup \operatorname{distTwo}(G, x)$, connectivity yields an edge $a \sim b$ with $a \in \operatorname{distTwo}(G, x)$ and $b$ at distance $3$ from $x$. Picking $u \in P \cap N(a)$ generates an odd-square bipartite component $(L, R)$ between $N(x)$ and $N(b)$ with $R \subseteq \operatorname{distTwo}(G, x)$. Double-counting edges between $P \cap L$ and $R$ modulo $2$: each $y \in P \cap L$ has even degree in $R$ (total $0$), whereas each $w \in R$ touches $P$ in an odd number of vertices (all forced into $L$ by component closure) and $|R|$ is odd (total $1$), contradiction.
2. Let $v_P = A \mathbf{1}_P \in \mathbb{F}_2^V$. By $A^2 = 0$ and symmetry of $A$, $v_P \cdot v_P = \mathbf{1}_P^{\mathsf{T}} A^2 \mathbf{1}_P = 0$. On the other hand, $(v_P)_x = |P| \equiv 1$, $(v_P)_y = |P \cap N(y)| \equiv 0$ for $y \in N(x)$, and $(v_P)_w = |P \cap N(w)| \equiv 1$ for every $w \in \operatorname{distTwo}(G, x)$. Since all vertices are accounted for, $0 = \sum_{v \in V} (v_P)_v = 1 + |\operatorname{distTwo}(G, x)| \pmod{2}$, so $|\operatorname{distTwo}(G, x)|$ is odd.
3. Finally, $|V| = 1 + |N(x)| + |\operatorname{distTwo}(G, x)|$ is the sum of $1$, an even degree, and an odd count, hence even. $\square$

---

## 4. $\mathbb{F}_2$-rank lower bounds and general odd-order bounds

Let `colSpace G` be the $\mathbb{F}_2$-column space $\operatorname{im}(A) \subseteq \mathbb{F}_2^V$, and let `nbrSpan G x` be the subspace spanned by the adjacency columns $\{A_{\cdot, u} : u \in N(x)\}$.

### Theorem 4.1 (Local-block rank-nullity lower bound)
In any connected Eulerian $r$-regular flat co-Eulerian graph with $r \ge 1$ and any vertex $x \in V$ (`rank_ge_deg_add_localBlockCount_sub_two`):
$$
r + \operatorname{localBlockCount}(G, x) - 2 \le \operatorname{rank}_{\mathbb{F}_2}(A).
$$
Moreover, equality forces every non-neighbour $w \ne x$ to lie in $\operatorname{distTwo}(G, x)$ (`distTwo_of_rank_eq_deg_add_localBlockCount_sub_two`).

*Proof sketch.*
1. **Dimension of `nbrSpan G x`.** Any linear combination $\sum_{u \in N(x)} c_u A_{\cdot, u} = 0$ must have constant coefficients $c_u$ (`nbrCol_linear_relation_const`): evaluating at $x$ gives $\sum c_u = 0$, and testing against triple-neighbour parities forces $c_u = c_v$ across all pairs $u, v \in N(x)$. Because $A^2 = 0$, the all-ones sum $\sum_{u \in N(x)} A_{\cdot, u}$ indeed vanishes. Thus $\dim(\operatorname{nbrSpan}(G, x)) = r - 1$.
2. **Block-parity linear map.** Define $\Phi_x : \operatorname{colSpace}(G) \to \mathbb{F}_2^{\operatorname{localBlocks}(G, x)}$ by $(\Phi_x(v))_P = \sum_{u \in P} v_u$. By `localBlocks_adj_even_in_nbr`, every neighbour column lies in $\ker(\Phi_x)$, so $\dim(\ker \Phi_x) \ge r - 1$.
3. **Image dimension.** Because every block $P$ has odd size and $\sum_{u \in P} A_{u, v} \equiv 0 \pmod{2}$ across $P$ for neighbours while $A_{\cdot, x}$ has weight $1$ on every block, the image of $\Phi_x$ lies in the even-sum hyperplane only on non-$x$ columns; pairing block-sum vectors `blockSumVec` with columns of $N(x)$ and $x$ shows $\dim(\operatorname{im} \Phi_x) \ge \operatorname{localBlockCount}(G, x) - 1$.
4. **Rank-nullity.** Therefore $\operatorname{rank}_{\mathbb{F}_2}(A) = \dim(\operatorname{im} \Phi_x) + \dim(\ker \Phi_x) \ge (r - 1) + (\operatorname{localBlockCount}(G, x) - 1) = r + \operatorname{localBlockCount}(G, x) - 2$. At equality, $\ker(\Phi_x) = \operatorname{nbrSpan}(G, x)$; any vertex $w$ at distance $\ge 3$ from $x$ has $A_{\cdot, w} \in \ker(\Phi_x) = \operatorname{nbrSpan}(G, x)$, contradicting `colVec_not_mem_nbrSpan_of_not_adj`. $\square$

### Corollary 4.2 (General and locally triangle-free odd-order bounds)
Let $G$ be a connected odd-order $r$-regular flat co-Eulerian graph with $|V| \ge 3$.
- **General bound** (`odd_order_flat_coeulerian_rank_and_order_bound`): $r \ge 8$, $4 \mid r$, $\operatorname{localBlockCount}(G, x) \ge 4$ for every $x$, $\operatorname{rank}_{\mathbb{F}_2}(A) \ge r + 2$, and since $2 \operatorname{rank}_{\mathbb{F}_2}(A) \le |V|$ with $|V|$ odd,
$$
2r + 5 \le |V|.
$$
- **Locally triangle-free bound** (`odd_order_triangle_free_flat_coeulerian_bound`): if $N(x)$ is an independent set at some vertex $x$, then every local block at $x$ is a singleton, so $\operatorname{localBlockCount}(G, x) = r$, $\operatorname{rank}_{\mathbb{F}_2}(A) \ge 2r - 2$, and hence
$$
4r - 3 \le |V| \qquad \text{and} \qquad 29 \le |V|.
$$

---

## 5. Elimination of $8$-regular odd-order graphs below order 29

Suppose $G$ is a connected odd-order flat co-Eulerian graph with $3 \le |V| < 29$ (so $|V| \le 27$). By Corollary 4.2, $r \ge 8$, $4 \mid r$, and $2r + 5 \le 27$, which forces $r = 8$. Moreover, $\operatorname{rank}_{\mathbb{F}_2}(A)$ is even and $2 \operatorname{rank}_{\mathbb{F}_2}(A) \le 27$, so $\operatorname{rank}_{\mathbb{F}_2}(A) \le 12$. Theorem 4.1 gives $8 + \operatorname{localBlockCount}(G, x) - 2 \le 12$, so every vertex $x$ has $\operatorname{localBlockCount}(G, x) \in \{4, 6\}$. Each possible odd-block partition of $8$ into $6$ or $4$ odd parts is eliminated in `DegreeEight.lean` using finite obstructions proved in `LocalModels.lean`:

1. **Six blocks: profile $\{3, 1, 1, 1, 1, 1\}$ (`degreeEight_not_six_localBlocks`).**
   Here $\operatorname{rank}_{\mathbb{F}_2}(A) = 12 = r + 6 - 2$, so Theorem 4.1 forces every non-neighbour $w \ne x$ to lie in $\operatorname{distTwo}(G, x)$, giving $|\operatorname{distTwo}(G, x)| = |V| - 9 \le 18$. The unique size-$3$ block $T$ is a triangle $K_3$ (`oddSquareGraph_card_three_complete`), and each $u \in T$ sees an orthonormal $5$-tuple of incidence vectors in $\mathbb{F}_2^5$ over the five singleton blocks, while the remaining $\le 3$ vertices in $\operatorname{distTwo}(G, x)$ not touching $T$ contribute nonzero even-weight vectors in $\mathbb{F}_2^5$. The classification of orthonormal $5$-tuples in $\mathbb{F}_2^5$ (`orthonormalFive_classification`, `not_crossCompatible_two_nonstandard`, `f2_five_nonstandard_even_compatible_bound`) yields `f2_five_orthonormal_edge_sum_le_thirty_one`: the sum of Hamming weights across three cross-compatible orthonormal bases and at most three nonzero cross-compatible even vectors is at most $31$. However, every singleton vertex has $7$ edges into $\operatorname{distTwo}(G, x)$, requiring $5 \times 7 = 35$ incidences, contradiction.

2. **Four blocks of profile $\{3, 3, 1, 1\}$ (`degreeEight_not_three_three_one_one`).**
   Each distance-two vertex touches either $2$ or $4$ of the four blocks. Because distinct vertices have distinct common-neighbour sets with $x$ (`commonNeighbors_ne_of_ne`), and each size-$3$ block is either $K_3$ or half of $C_6$ (in both cases a vertex touching the block has $1$ or $3$ neighbours in it, with strong parity constraints), injectivity into the $3 \times 3$ product of the two triple blocks bounds the vertices touching both triple blocks by at most $9$. Double-counting edges from all four blocks into $\operatorname{distTwo}(G, x)$ forces $|\operatorname{distTwo}(G, x)| \ge 21$, hence $|V| \ge 1 + 8 + 21 = 30 > 27$, contradiction.

3. **Four blocks of profile $\{5, 1, 1, 1\}$ (`degreeEight_not_five_one_one_one`).**
   By `oddSquareGraph_card_five_classification`, the $5$-block $B$ is either $K_5$ or a $5$-vertex bowtie (`IsBowtieGraph`). In the $K_5$ case, `tripleOddSubset_complete_card_le_one` restricts every non-empty intersection $B \cap N(w)$ to size $1$; in the bowtie case, `bowtie_tripleOddSubset_spec` and `bowtie_triple_subset_card_le_four` bound the number of distance-two vertices having intersection size $3$ with $B$ by at most $4$. Combining the block incidence counts with Theorem 3.3 (no single block can be touched by all of $\operatorname{distTwo}(G, x)$) eliminates all vertices touching all four blocks and forces $|V| = 27$. Counting incidences then produces two vertex-disjoint triangles in the auxiliary codegree-$2$ graph on $N(x)$, contradicting `no_two_disjoint_triangles_of_independent_and_nonedge`.

Putting these cases together proves `degreeEight_no_odd_order_lt_twenty_nine` and therefore the Main Non-Existence Theorem (`no_odd_order_flat_coeulerian_lt_twenty_nine`): every connected odd-order flat co-Eulerian graph with $|V| \ge 3$ satisfies $|V| \ge 29$. $\blacksquare$

---

## 6. Cross-reference table

| Mathematical result | Lean file | Declaration (`FlatCoEulerianGraphs.*`) |
|---|---|---|
| Core definitions (`commonNeighbors`, `tripleNeighbors`, `IsEulerian`, `IsCoEulerian`, `flatTripleTest`, `IsFlatCoEulerian`, `adjMatrixZ2`, `colSpace`, `transportMatrix`, `localBlocks`, `localBlockCount`, `distTwo`) | `Challenge.lean`, `FlatCoEulerianGraphs/ChallengeDefs.lean` | `commonNeighbors`, `tripleNeighbors`, `IsEulerian`, `IsCoEulerian`, `flatTripleTest`, `IsFlatCoEulerian`, `adjMatrixZ2`, `colSpace`, `transportEntry`, `transportMatrix`, `bipartiteStep`, `bipartiteLeftComponent`, `localBlock`, `localBlocks`, `localBlockCount`, `distTwo` |
| Nilpotence $A^2 = 0$, parallel transport transpose, product formula, path-independence equivalence (Majid Lemma 4.2), round-trip inverse | `FlatCoEulerianGraphs/Defs.lean` | `adjMatrixZ2_sq_eq_zero`, `transportMatrix_transpose`, `transport_mul_apply`, `isFlatCoEulerian_iff_transport_const`, `IsFlatCoEulerian.transport_return_eq_one` |
| Even complete-graph witness $K_{2m}$ | `FlatCoEulerianGraphs/Defs.lean`, `FlatCoEulerianGraphs/MainTheorems.lean` | `completeGraph_even_isFlatCoEulerian`, `completeGraph_even_flat_coeulerian_witness` |
| Regularity, odd triple-neighbours, distinct neighbourhoods, Eulerian & $4 \mid r$ (Majid Prop. 4.4) | `FlatCoEulerianGraphs/Structure.lean` | `IsFlatCoEulerian.neighborFinset_card_eq_of_adj`, `IsFlatCoEulerian.exists_regular_degree`, `IsFlatCoEulerian.odd_tripleNeighbors`, `IsFlatCoEulerian.ne_neighborFinset`, `IsFlatCoEulerian.odd_order_eulerian_and_four_dvd` |
| Even $\mathbb{F}_2$-rank and $2 \operatorname{rank}(A) \le n$ | `FlatCoEulerianGraphs/Structure.lean` | `even_finrank_range_of_symm_zero_diag`, `two_mul_finrank_range_le_of_sq_eq_zero`, `adjMatrixZ2_even_rank`, `adjMatrixZ2_two_mul_rank_le` |
| Cubical covering theorem $|V| \mid 2^r$ (Majid Prop. 4.5) and $r \ge 8$ | `FlatCoEulerianGraphs/Structure.lean` | `IsFlatCoEulerian.cubical_covering_dvd_pow`, `IsFlatCoEulerian.odd_order_deg_ge_eight` |
| Small odd-square classifications ($K_3$, $K_5$, bowtie, $C_6$ halves) | `FlatCoEulerianGraphs/LocalModels.lean` | `oddSquareGraph_card_three_complete`, `tripleOddSubset_complete_card_le_one`, `oddSquareGraph_card_five_classification`, `bowtie_tripleOddSubset_spec`, `oddSquareBipartite_card_three_deg_two` |
| Finite obstructions in degree 8 ($\mathbb{F}_2^5$ weight bound $\le 31$, bowtie triple bound $\le 4$, disjoint triangles) | `FlatCoEulerianGraphs/LocalModels.lean` | `orthonormalFive_classification`, `not_crossCompatible_two_nonstandard`, `f2_five_nonstandard_even_compatible_bound`, `f2_five_orthonormal_edge_sum_le_thirty_one`, `bowtie_triple_subset_card_le_four`, `no_two_disjoint_triangles_of_independent_and_nonedge` |
| Theorem 3.1 (odd-square bipartite components) & Theorem 3.2 (block parity) | `FlatCoEulerianGraphs/BipartiteBlocks.lean` | `IsFlatCoEulerian.bipartiteComponent_odd_square`, `oddSquareBlock_subset_zero_or_odd`, `IsFlatCoEulerian.localBlocks_touch_zero_or_odd`, `IsFlatCoEulerian.localBlocks_trichotomy` |
| Theorem 3.3 (All-Touching Block, Two-Block Even-Order, $\ge 4$ blocks) | `FlatCoEulerianGraphs/BipartiteBlocks.lean`, `FlatCoEulerianGraphs/MainTheorems.lean` | `IsFlatCoEulerian.even_card_of_all_distTwo_touch_block`, `all_distTwo_touch_block_even_order`, `IsFlatCoEulerian.even_card_of_two_localBlocks`, `two_block_flat_coeulerian_even_order`, `IsFlatCoEulerian.four_le_localBlockCount_of_odd_card` |
| Theorem 4.1 (rank-nullity lower bound and diameter-two tightness) | `FlatCoEulerianGraphs/RankBounds.lean` | `IsFlatCoEulerian.nbrCol_linear_relation_const`, `IsFlatCoEulerian.colVec_not_mem_nbrSpan_of_not_adj`, `IsFlatCoEulerian.rank_ge_deg_add_localBlockCount_sub_two`, `IsFlatCoEulerian.distTwo_of_rank_eq_deg_add_localBlockCount_sub_two` |
| Corollary 4.2 (general odd-order bounds and locally triangle-free bounds) | `FlatCoEulerianGraphs/RankBounds.lean`, `FlatCoEulerianGraphs/MainTheorems.lean` | `IsFlatCoEulerian.odd_order_rank_ge_deg_add_two`, `odd_order_flat_coeulerian_rank_and_order_bound`, `IsFlatCoEulerian.odd_order_triangleFree_bound`, `odd_order_triangle_free_flat_coeulerian_bound` |
| Section 5 (degree-8 elimination and main $n \ge 29$ non-existence theorem) | `FlatCoEulerianGraphs/DegreeEight.lean`, `FlatCoEulerianGraphs/MainTheorems.lean` | `degreeEight_not_six_localBlocks`, `degreeEight_not_three_three_one_one`, `degreeEight_not_five_one_one_one`, `degreeEight_not_four_localBlocks`, `degreeEight_no_odd_order_lt_twenty_nine`, `no_odd_order_flat_coeulerian_lt_twenty_nine` |

---

## 7. References and verification note

- S. Majid, *Quantum Riemannian geometries on graphs over $\mathbb{F}_2$*, `arXiv:2611.39915v1` (November 2026). [arXiv:2611.39915v1](https://arxiv.org/abs/2611.39915v1)

**Verification and disclosure.** The formalization in `Challenge.lean`, `Solution.lean`, and `FlatCoEulerianGraphs/*.lean` compiles sorry-free under Lean `v4.35.0` using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`) and is configured for Palomar Comparator verification (`comparator.json`). The proof and Lean formalization were developed with automated assistance under human supervision and audited against `arXiv:2611.39915v1`; no independent human peer review has been performed yet.
