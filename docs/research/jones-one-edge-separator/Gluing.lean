import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace JonesGluing
open SimpleGraph

variable {V : Type} {G H : SimpleGraph V}

/-- A walk can only use the other graph after its last visit to the support
of the first, when the other graph connects no distinct support vertices. -/
private theorem split {S : Set V} {u v : V} (h : (G ⊔ H).Reachable u v)
    (hu : u ∈ S) (sub : G.support ⊆ S)
    (sep : ∀ a ∈ S, ∀ b ∈ S, H.Reachable a b → a = b) :
    ∃ a ∈ S, G.Reachable u a ∧ H.Reachable a v := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨u, hu, .rfl, .rfl⟩
  | @tail x y _ e ih =>
    obtain ⟨a, ha, h₁, h₂⟩ := ih
    rcases e with e | e
    · have hx : x ∈ S := sub ⟨y, e⟩
      have hy : y ∈ S := sub ⟨x, e.symm⟩
      have eq := sep a ha x hx h₂
      subst a
      exact ⟨y, hy, h₁.trans e.reachable, .rfl⟩
    · exact ⟨a, ha, h₁, h₂.trans e.reachable⟩

private theorem firstContact {u v : V} (h : (G ⊔ H).Reachable u v) :
    H.Reachable u v ∨ ∃ a ∈ G.support, H.Reachable u a := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .inl .rfl
  | @tail x y _ e ih =>
    rcases ih with h | h
    · rcases e with e | e
      · exact .inr ⟨x, ⟨y, e⟩, h⟩
      · exact .inl (h.trans e.reachable)
    · exact .inr h

/-- The union remains a forest if each component of the second forest
contains at most one vertex incident to an edge of the first. -/
theorem forest_union (g : G.IsAcyclic) (h : H.IsAcyclic)
    (sep : ∀ a ∈ G.support, ∀ b ∈ G.support, H.Reachable a b → a = b) :
    (G ⊔ H).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v e
  rw [isBridge_iff, deleteEdges_sup]
  intro reach
  let d : Set (Sym2 V) := {s(u,v)}
  have inc : G.deleteEdges d ≤ G := deleteEdges_le _
  have inc' : H.deleteEdges d ≤ H := deleteEdges_le _
  have sub : (G.deleteEdges d).support ⊆ G.support := by
    rintro a ⟨w,hw⟩
    exact ⟨w,inc hw⟩
  rcases e with e | e
  · have hu : u ∈ G.support := ⟨v,e⟩
    have hv : v ∈ G.support := ⟨u,e.symm⟩
    have hb := isAcyclic_iff_forall_adj_isBridge.mp g e
    have hr : (G.deleteEdges d ⊔ H).Reachable u v := reach.mono (sup_le_sup le_rfl inc')
    obtain ⟨a,ha,hg,hh⟩ := split hr hu sub sep
    have hvv : (G.deleteEdges d).Reachable a v := (sep a ha v hv hh).symm ▸ SimpleGraph.Reachable.rfl
    exact isBridge_iff.mp hb (hg.trans hvv)
  · have hb := isAcyclic_iff_forall_adj_isBridge.mp h e
    apply isBridge_iff.mp hb
    rcases firstContact reach with hx | ⟨a,ha,hua⟩
    · exact hx
    rcases firstContact reach.symm with hy | ⟨b,hb',hvb⟩
    · exact hy.symm
    have eq := sep a (sub ha) b (sub hb')
      (((hua.mono inc').symm.trans (show H.Reachable u v from e.reachable)).trans (hvb.mono inc'))
    subst b
    exact hua.trans hvb.symm


/-- The shared edges may be assigned to the first side. The second side
must separate the first side's support after those edges are removed. -/
theorem shared_edges (g : G.IsAcyclic) (h : H.IsAcyclic)
    (sep : ∀ a ∈ G.support, ∀ b ∈ G.support,
      (H.deleteEdges G.edgeSet).Reachable a b → a = b) :
    (G ⊔ H).IsAcyclic := by
  have hf := forest_union g (h.anti (deleteEdges_le G.edgeSet)) sep
  have eq : G ⊔ H.deleteEdges G.edgeSet = G ⊔ H := by
    ext x y
    simp only [sup_adj, deleteEdges_adj, mem_edgeSet]
    tauto
  exact eq ▸ hf

/-- In a forest, a shared edge is the only path between its endpoints.
Removing the shared edge therefore makes the union criterion applicable
when every surviving terminal pair is adjacent. -/
theorem shared_clique (g : G.IsAcyclic) (h : H.IsAcyclic)
    (pairs : ∀ a ∈ G.support, ∀ b ∈ G.support,
      a ≠ b → H.Reachable a b → G.Adj a b ∧ H.Adj a b) :
    (G ⊔ H).IsAcyclic := by
  apply shared_edges g h
  intro a ha b hb r
  by_contra ne
  obtain ⟨hg,hh⟩ := pairs a ha b hb ne (r.mono (deleteEdges_le _))
  have br := isAcyclic_iff_forall_adj_isBridge.mp h hh
  apply isBridge_iff.mp br
  apply r.mono
  intro x y e
  obtain ⟨e₁,e₂⟩ := deleteEdges_adj.mp e
  refine deleteEdges_adj.mpr ⟨e₁, ?_⟩
  intro he
  apply e₂
  rw [Set.mem_singleton_iff] at he
  rw [he]
  exact hg

end JonesGluing
