import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace JonesBoundary
open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- Two simple paths from opposite sides of a separator produce a cycle if
their common support consists only of the two endpoints. -/
theorem joins {x y : V} (p q : G.Walk x y) (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ v ∈ p.support, v ∈ q.support → v = x ∨ v = y)
    (hlen : 1 < p.length) : (p.append q.reverse).IsCycle := by
  have tail (a b : V) (w : G.Walk a b) (hw : w.IsPath) : a ∉ w.support.tail := by
    have hh := hw.support_nodup
    rw [← w.cons_tail_support, List.nodup_cons] at hh
    exact hh.1
  have hd : p.support.tail.Disjoint q.reverse.support.tail := by
    intro v hv hv'
    have hps : v ∈ p.support := List.mem_of_mem_tail hv
    have hqs : v ∈ q.support := by
      have hqr : v ∈ q.reverse.support := List.mem_of_mem_tail hv'
      simpa only [Walk.support_reverse,List.mem_reverse] using hqr
    rcases hinter v hps hqs with he|he
    · exact tail x y p hp (he ▸ hv)
    · exact tail y x q.reverse ((Walk.isPath_reverse_iff q).mpr hq) (he ▸ hv')
  exact hp.isCycle_append ((Walk.isPath_reverse_iff q).mpr hq) hd (Or.inl hlen)

#print axioms joins
end JonesBoundary
