import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace JonesForest
open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private lemma crossing {x y : V} (p : G.Walk x y) (A B : V → Prop)
    (ha : A x) (hb : B y)
    (hstep : ∀ u v, s(u,v) ∈ p.edges → (A u ∧ A v) ∨ (B u ∧ B v)) :
    ∃ m ∈ p.support, A m ∧ B m := by
  induction p with
  | nil => exact ⟨_, by simp, ha, hb⟩
  | @cons u v w e p ih =>
    rcases hstep u v (by simp) with h|h
    · obtain ⟨m, hm, hma, hmb⟩ := ih h.2 hb (fun a b h' => hstep a b (by simp [h']))
      exact ⟨m, by simp [hm], hma, hmb⟩
    · exact ⟨u, by simp, ha,h.1⟩

/-- In a forest, the simple path from x to z contains a common
vertex of any walks from x to y and y to z. -/
theorem median {x y z : V} (h : G.IsAcyclic)
    (p : G.Walk x y) (q : G.Walk y z) (r : G.Walk x z)
    (hr : r.IsPath) :
    ∃ m, m ∈ p.support ∧ m ∈ q.support ∧ m ∈ r.support := by
  classical
  have eq : (p.append q).toPath = (⟨r,hr⟩ : G.Path x z) :=
    (h.subsingleton_path x z).elim _ _
  have hsub : r.edges ⊆ p.edges ++ q.edges := by
    have hs := (p.append q).edges_toPath_subset_edges
    rw [eq, Walk.edges_append] at hs
    exact hs
  obtain ⟨m, hm, hmp, hmq⟩ := crossing r (· ∈ p.support) (· ∈ q.support)
    p.start_mem_support q.end_mem_support (by
      intro u v he
      rcases List.mem_append.mp (hsub he) with he'|he'
      · exact Or.inl ⟨p.fst_mem_support_of_mem_edges he',p.snd_mem_support_of_mem_edges he'⟩
      · exact Or.inr ⟨q.fst_mem_support_of_mem_edges he',q.snd_mem_support_of_mem_edges he'⟩)
  exact ⟨m,hmp,hmq,hm⟩

#print axioms median

def ReachAvoiding {x y : V} (G : SimpleGraph V) (m : V) : Prop :=
  ∃ p : G.Walk x y, m ∉ p.support

theorem median_separates {x y z : V} (h : G.IsAcyclic)
    (hxy : G.Reachable x y) (hyz : G.Reachable y z) :
    ∃ m, ¬ReachAvoiding (x := x) (y := y) G m ∧
      ¬ReachAvoiding (x := y) (y := z) G m ∧
      ¬ReachAvoiding (x := x) (y := z) G m := by
  classical
  obtain ⟨p,hp⟩ := hxy.exists_isPath
  obtain ⟨q,hq⟩ := hyz.exists_isPath
  obtain ⟨r,hr⟩ := (hxy.trans hyz).exists_isPath
  obtain ⟨m, hp', hq', hr'⟩ := median h p q r hr
  refine ⟨m, ?_, ?_, ?_⟩
  all_goals
    rintro ⟨walk,havoid⟩
    have hw := Walk.support_toPath_subset_support walk
    first
    | have he : walk.toPath = ⟨p,hp⟩ := (h.subsingleton_path x y).elim _ _
      rw [he] at hw
      exact havoid (hw hp')
    | have he : walk.toPath = ⟨q,hq⟩ := (h.subsingleton_path y z).elim _ _
      rw [he] at hw
      exact havoid (hw hq')
    | have he : walk.toPath = ⟨r,hr⟩ := (h.subsingleton_path x z).elim _ _
      rw [he] at hw
      exact havoid (hw hr')

#print axioms median_separates
end JonesForest
