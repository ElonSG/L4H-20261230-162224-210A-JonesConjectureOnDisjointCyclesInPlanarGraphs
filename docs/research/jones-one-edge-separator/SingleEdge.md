# A three-vertex separator with one edge in Jones' conjecture

Let $G$ be a vertex-minimum counterexample to the Jones bound among finite simple planar graphs. Let $S=\{x,y,z\}$ be a vertex separator inducing exactly the edge $xy$. Assume the two components $A$ and $B$ of $G-S$ each see all three terminals. Write $a=cp(G[A])$, $b=cp(G[B])$ and $p=cp(G)$, with $cp$ the maximum vertex-disjoint cycle packing number.

**Claim.** Under these hypotheses $p=a+b$. Thus the additional packing cycle that a cut can contribute in general cannot occur at a cut of this type in a vertex-minimum counterexample.

For the original problem see [Kloks, Lee and Liu, §3](https://optimization-online.org/wp-content/uploads/2001/07/355.pdf#page=8). The [subcubic proof, §2](https://arxiv.org/pdf/1912.01570v1) asks about the structure of three-vertex separators in a minimum counterexample. The [topic discussion](https://github.com/lean4human/L4H-20261230-162224-210A-JonesConjectureOnDisjointCyclesInPlanarGraphs/issues/2) gives the preceding triangle, path and independent-separator results. [Bärnkopf and Győri, Theorem 1.7](https://arxiv.org/pdf/2401.07376v4) treat based planar graphs. [McBee, Theorems 2 and 4](https://zenodo.org/records/25640515) reports the result for packing at most two and for packing three with maximum degree at most four.

## Budgets and path witnesses

Deleting any two vertices preserves $p$: otherwise a feedback set after deletion and the two deleted vertices cost at most $2(p-1)+2$. Taking all of $S$ plus feedback sets of the two components costs at most $2(a+b)+3$. These observations give $a+b\le p\le a+b+1$. Assume $p=a+b+1$. With only one terminal $s$ retained, a simple cycle lies on one side. The combined packing number is preserved, so $s$ increases the packing number on at least one exclusive side. Distinct terminals cannot increase opposite sides, since the two larger packings would combine. Hence all three increase the same side, called $A$. For every proper $U\subset S$, an excluded singleton gives $a+1$ cycles on the $A$ side disjoint from $B\cup U$. Consequently $cp(G[B\cup U])=b$. Also $cp(G[A\cup S])=a+1$ by combining with an exclusive $b$-packing.

Call a missing pair $xz$ or $yz$ **active on $B$** if its endpoints are joined by a path internally in $B$ disjoint from a $b$-packing in $G[B]$. Equivalently, on $G[B\cup\{u,z\}]$ adding $uz$ raises the packing number above $b$. For the reverse implication, remove the added edge in the unique packed cycle using it. For the forward implication, append that edge to the path.

The planar operations used below are justified by contracting the opposite component to a hub at the three terminals. A path through the opposite component permits adding a single terminal edge. All missing edges can be added on one side by replacing the opposite hub with a triangle on its three neighbors. In an embedding this uses the boundary of a small neighborhood of the three hub edges. Existing terminal edges can be retained.

## At most one missing pair is active

If both are active, complete $S$ to a triangle on the $A$ side. A packing of $a+2$ in this smaller planar graph must use a newly added edge. The two such edges have common endpoint $z$. If a single cycle uses both, the other $a+1$ cycles lie entirely in $A$, which is impossible. Thus a packing of $a+2$ uses precisely one new edge. Replace it by the corresponding path through $B$ and add the $b$ cycles avoiding that path, contradicting $p=a+b+1$.

The completed side therefore has a feedback set of size at most $2(a+1)$. The set hits the terminal triangle. Let $U$ be its surviving terminals. There is a feedback set of size at most $2b$ on $G[B\cup U]$. If two terminals survive and their edge is new, removing the new edge from the first forest disconnects them on the $A$ side. If the two terminals retain the old edge $xy$, the forests glue along that edge. If at most one survives, the forests glue at at most one vertex. The resulting feedback set costs at most $2p$, a contradiction.

## Contract the separator edge on the opposite side

In $G[B\cup S]$ contract $xy$ to $w$, retaining parallel edges and deleting the contracted edge. Call the result $Q$. We may apply the Jones bound to any smaller planar multigraph, with loops and pairs of parallel edges counted as cycles. Indeed, a smallest multigraph failing the bound among those smaller than $G$ would have a loop or parallel edge pair. Deleting the at most two vertices of that cycle leaves a yet smaller multigraph and reduces its packing number by at least one. This pays for the deleted vertices, a contradiction.

The graph $Q$ has packing number $b$. A packing of $b+1$ would have one cycle through $w$, since deleting $w$ leaves $B\cup\{z\}$. Lift that cycle by replacing passage through $w$ by its attachment vertex or by the edge $xy$. Parallel edges of a digon incident to $w$ lift to distinct attachments at $x,y$, since $G$ is simple. The lift has to use all three terminals, since every proper terminal subset on the $B$ side has packing number $b$. Therefore it uses $xy$ and visits $z$. Removing $xy$ and splitting the remaining path at $z$ gives witnesses for both $xz$ and $yz$, disjoint from the remaining $b$ cycles, which are entirely in $B$. This contradicts the previous step.

### Neither missing pair is active

Add $wz$ to $Q$. This is planar by routing it through $A$ before contracting $xy$. The added edge cannot raise the packing number. If an enlarged packing uses $wz$, removing it and lifting the remaining path through the attachment at $w$ gives a path from $x$ or $y$ to $z$, internally in $B$. The other $b$ cycles are entirely in $B$ and avoid it, contradicting inactivity.

Take a feedback set $Y$ of this augmented graph of size at most $2b$. If it contains $w$, remove $Y\setminus\{w\}$ in $B\cup\{z\}$ and delete all of $S$. This leaves a forest in $B$. Together with an exclusive feedback set in $A$, the cost is at most $(2b-1)+3+2a=2p$.

If $w$ is retained, discard $wz$ and expand $w$ to $xy$ while restoring all the original attachments. This preserves a forest, because replacing a vertex of a tree by an edge adds one vertex and one edge to its connected component. If $z$ survives, it cannot reach either $x$ or $y$ on this side, since $wz$ was its unique path to $w$ in the augmented forest. Now take a feedback set of size at most $2(a+1)$ on $G[A\cup S]$. After deleting the union, the only pair the $B$ side can join among distinct surviving terminals is $xy$, and then its path is the common edge. The two forests glue.

### Exactly one missing pair is active

Assume it is $xz$. Add $xz$ to $G[A\cup S]$ to make $F$. A packing of $a+2$ in $F$ would use the new edge. As $xz$ is active, substituting its $B$ path and adjoining the $b$ cycles gives a packing of $a+b+2$ in $G$. Thus $F$ has a feedback set $X$ of size at most $2(a+1)$.

If $X$ deletes a terminal, let $U$ be its surviving terminals.

- If $U=\{y,z\}$, add $yz$ on the $B$ side. This has packing number $b$ since $yz$ is inactive. Removing its feedback set and then the added edge separates $y$ from $z$ on this side.
- If $U=\{x,z\}$, removing $xz$ from $F-X$ separates them on the $A$ side. The $B$ side has packing number $b$.
- If $U=\{x,y\}$ or $|U|\le1$, the $B$ side has packing number $b$ and the two forests glue along their common edge, vertex or empty set.

In each branch the combined feedback set costs at most $2p$. If $X$ keeps all terminals, the path $y-x-z$ is the unique connection between them in the forest $F-X$. Removing $xz$ separates $z$ from $x,y$ on the $A$ side. Take a feedback set $Y$ of $Q$ of size at most $2b$. When $w$ is selected, replace it with $S$ and take an exclusive feedback set in $A$ as before. When $w$ survives, expand $w$ to $xy$ in the forest $Q-Y$. The two forests then glue because the only shared terminal connection on the $A$ side is the common edge $xy$. This completes the contradiction.

## When the packing is exactly the sum

Return to the one-edge case and suppose $p=a+b$. Then the two full sides have packing numbers $a,b$. Call a missing pair **active on a full side** if adding that edge raises its packing number. A **clean witness** is a path between the pair internally in the exclusive component, disjoint from a maximum packing there.

First, if $xz$ is inactive on the full $A$ side, take a feedback set $X$ of size at most $2a$ after adding $xz$ there. If $x$ survives, the deleted-side forest after discarding $xz$ cannot connect $z$ to $x$ or, when $y$ survives, to $y$. Indeed, the augmented forest contains $xy$ whenever both survive. The only possible common connection is the edge $xy$, so a full $B$ feedback set suffices. If $x$ is deleted, the only possible difficult pair is $yz$. Unless the $B$ side has a clean witness for $yz$, add $yz$ on $B\cup\{y,z\}$ and take a feedback set of size at most $2b$. Removing the added edge disconnects the pair on the $B$ side. The two forests then glue with total budget $2p$. Thus inactivity of $xz$ on one full side forces a clean witness for $yz$ on the opposite side. The same holds with the names or sides interchanged.

Second, a clean witness for $xz$ on $B$ forbids activation of $xz$ on the full $A$ side. Otherwise substitute the path for the added edge in the larger packing on $A\cup S$ and include the exclusive $b$-packing. The result would have size $p+1$. Consequently even a single clean witness forces **both** missing pairs to be clean on the same side, and both inactive on the opposite full side.

The alternative in the absence of any clean witness is particularly restrictive. Both missing pairs are then active on both full sides. For each of these four activations, remove the added edge from the packing. This gives an endpoint path disjoint from a full packing on the same side. The third terminal must be in that packing. Otherwise the path either avoids the third terminal, giving a clean witness, or visits it. In the latter case the subpath from that terminal to $z$ gives a clean witness for the other missing pair. In particular, the packing on each side contains a cycle through the third terminal disjoint from the endpoint path. This also requires $a,b\ge1$.

## A stronger restriction for an independent separator

For an independent triple with $p=a+b+1$, call a pair **strong on $A$** if adding its edge alone gives $a+2$ cycles. At least one such pair exists by the triangle-completion argument. In fact **at least two pairs are strong**. Suppose only $xz$ is strong. Add $xy,yz$ to the full $A$ side. A packing of $a+2$ would use precisely one of these edges, since using both would leave $a+1$ cycles entirely in $A$. This contradicts the failure of both pairs to be strong. Take a feedback set of size at most $2(a+1)$ in the augmented side.

If $y$ survives, the surviving terminals are separated after the added edges are discarded. When both $x,z$ survive this follows from uniqueness of the path $x-y-z$ in the forest. If $y$ is deleted, the only possible common pair is $xz$. On $B\cup\{x,z\}$ we can then add $xz$ without increasing the packing number above $b$ because a clean witness on $B$ would contradict strength on $A$. Again the two feedback sets combine at cost at most $2p$, a contradiction. Thus at least two pairs are strong, and neither of them can have a clean witness on $B$.

## Verified scope

The Lean files verify the gluing criterion for two forests with three shared terminals after common edges are assigned to one side, the packing witness for adding or removing a single edge, and the finite budgets. The graph contractions, drawing operations and full case analysis are written proofs. The reduction leaves the $p=a+b$ case open for a separator with one edge. The general planar conjecture remains open.

## Reproduction

Use Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [target](../../../lean/targets/proposition/Target.lean) has SHA-256 `077bc5b51b157156cece1778c8d81e502a9a82b26d3e50936b81055043128c5e`. From this directory with the pinned dependencies built, run in a fresh copy.

```sh
set -eu
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 --trust=0 -DwarningAsError=true -o Target.olean ../../../lean/targets/proposition/Target.lean
for module in Gluing Contacts Budget Activation
do
  lean -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
done
```

Codex GPT-6 derived and verified these results. Original contributions by Haobo Ma, ORCID 0009-0008-4944-977X, are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
