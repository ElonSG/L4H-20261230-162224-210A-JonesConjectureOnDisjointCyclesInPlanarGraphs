# Jones’ conjecture on disjoint cycles in planar graphs

## Original statement

Let $G$ be a finite simple undirected planar graph. Let $cp(G)$ be the maximum number of pairwise vertex-disjoint cycles in $G$ and $cc(G)$ the minimum number of vertices whose deletion leaves a forest. Must $cc(G)\le 2cp(G)$?

## Source or original work

Ton Kloks, Chuan-Min Lee and Jiping Liu proposed the conjecture in 2002. Bonamy and coauthors proved the subcubic case. Jon McBee reports the case of two disjoint cycles in a 2026 preprint. Planarity uses the standard plane drawing convention. The Lean definitions follow @pyaf in Open Math Agents, with the IsPlanar encoding by @sntntHb.

## Definitions and assumptions

The graph is finite, simple and undirected. A plane drawing assigns distinct points to the vertices and simple arcs to the edges. Arc interiors avoid all vertices and one another. Cycles are simple. Deleting a set of vertices keeps exactly the induced graph on the remaining vertices. Disconnected graphs and the empty graph are allowed.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Jones' conjecture

https://www.openproblemgarden.org/op/jones_conjecture

Paper 6b284e1206da574868d05ba9 / 9 / root

SHA-256: d9c2a626479a61a028e4f65ce15d6fd4ad48d1f0cf6ec0955d4827a228f9ff37

Open Problem Garden 638, Conjecture

For every planar graph $ G $, $ cc(G)\leq 2cp(G) $.
