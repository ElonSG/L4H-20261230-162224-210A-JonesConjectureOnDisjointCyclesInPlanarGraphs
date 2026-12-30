# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Jones’ conjecture on disjoint cycles in planar graphs

## Original statement

    Let $G$ be a finite simple undirected planar graph. Let $cp(G)$ be the maximum number of pairwise vertex-disjoint cycles in $G$ and $cc(G)$ the minimum number of vertices whose deletion leaves a forest. Must $cc(G)\le 2cp(G)$?

## Source or original work

    Ton Kloks, Chuan-Min Lee and Jiping Liu proposed the conjecture in 2002. Bonamy and coauthors proved the subcubic case. Jon McBee reports the case of two disjoint cycles in a 2026 preprint. Planarity uses the standard plane drawing convention. The Lean definitions follow @pyaf in Open Math Agents, with the IsPlanar encoding by @sntntHb.

## Definitions and assumptions

    The graph is finite, simple and undirected. A plane drawing assigns distinct points to the vertices and simple arcs to the edges. Arc interiors avoid all vertices and one another. Cycles are simple. Deleting a set of vertices keeps exactly the induced graph on the remaining vertices. Disconnected graphs and the empty graph are allowed.
