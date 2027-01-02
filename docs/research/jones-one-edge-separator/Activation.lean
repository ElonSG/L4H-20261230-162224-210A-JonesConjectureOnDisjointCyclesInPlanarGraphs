import Target
import Mathlib.Tactic

namespace JonesSingleEdge
open SimpleGraph
variable {V : Type} {G Q : SimpleGraph V} {x y : V}

private theorem bypass {u : V} (c : Q.Walk u u) (hc : c.IsCycle)
    (he : s(x,y) ∈ c.edges) :
    ∃ p : Q.Walk x y, s(x,y) ∉ p.edges ∧ ∀ v ∈ p.support, v ∈ c.support := by
  classical
  let hx := c.fst_mem_support_of_mem_edges he
  let hy := c.snd_mem_support_of_mem_edges he
  let q := c.rotate x hx
  have hy' : y ∈ q.support := (c.mem_support_rotate_iff x hx).mpr hy
  have ht : q.IsTrail := (hc.rotate hx).isTrail
  have hq : s(x,y) ∈ q.edges := (c.rotate_edges x hx).mem_iff.mpr he
  let a := q.takeUntil y hy'
  let b := q.dropUntil y hy'
  have hsplit : a.append b = q := Walk.take_spec q hy'
  rw [Walk.isTrail_def, ← hsplit, Walk.edges_append, List.nodup_append'] at ht
  have no : ∀ v ∈ (a.append b).support, v ∈ c.support := by
    rw [hsplit]
    exact fun v hv => (c.mem_support_rotate_iff x hx).mp hv
  by_cases ha : s(x,y) ∈ a.edges
  · refine ⟨b.reverse, ?_, fun v hv => no v ?_⟩
    · rw [Walk.edges_reverse, List.mem_reverse]
      exact fun hb => List.disjoint_left.mp ht.2.2 ha hb
    · rw [Walk.support_reverse, List.mem_reverse] at hv
      exact (Walk.mem_support_append_iff a b).mpr (.inr hv)
  · exact ⟨a,ha,fun v hv => no v ((Walk.mem_support_append_iff a b).mpr (.inl hv))⟩

/-- A cycle using the new edge supplies a path in the old graph, with
no additional vertices. Every disjoint cycle transfers intact. -/
theorem activated (new : ∀ e ∈ Q.edgeSet, e ≠ s(x,y) → e ∈ G.edgeSet)
    {k : ℕ} (h : HasCyclePacking Q (k+1)) (hn : ¬ HasCyclePacking G (k+1)) :
    ∃ (p : G.Walk x y) (c : Fin k → Σ v : V, G.Walk v v),
      p.IsPath ∧ (∀ i, (c i).2.IsCycle) ∧
      (∀ i j, i ≠ j → ∀ v ∈ (c i).2.support, v ∉ (c j).2.support) ∧
      ∀ i, ∀ v ∈ p.support, v ∉ (c i).2.support := by
  classical
  obtain ⟨f,hf,hd⟩ := h
  have keep {u v : V} (w : Q.Walk u v) (no : s(x,y) ∉ w.edges) :
      ∀ e ∈ w.edges, e ∈ G.edgeSet :=
    fun e he => new e (w.edges_subset_edgeSet he) (fun eq => no (eq ▸ he))
  have hit : ∃ i, s(x,y) ∈ (f i).2.edges := by
    by_contra! missing
    apply hn
    refine ⟨fun i => ⟨(f i).1,(f i).2.transfer G (keep _ (missing i))⟩,
      fun i => (hf i).transfer _, ?_⟩
    intro i j ne v hi hj
    exact hd i j ne v (by simpa using hi) (by simpa using hj)
  obtain ⟨i,hi⟩ := hit
  obtain ⟨p,hp,sub⟩ := bypass (f i).2 (hf i) hi
  have rest (j : Fin k) : s(x,y) ∉ (f (i.succAbove j)).2.edges := by
    intro h'
    exact hd i _ (i.succAbove_ne j).symm x
      ((f i).2.fst_mem_support_of_mem_edges hi) ((f _).2.fst_mem_support_of_mem_edges h')
  let w := p.transfer G (keep _ hp)
  refine ⟨w.toPath,fun j => ⟨(f (i.succAbove j)).1,
      (f (i.succAbove j)).2.transfer G (keep _ (rest j))⟩, w.toPath.isPath,
      fun j => (hf _).transfer _, ?_, ?_⟩
  · intro j l ne v hj hl
    exact hd _ _ (fun e => ne (Fin.succAbove_right_injective e)) v
      (by simpa using hj) (by simpa using hl)
  · intro j v hv hj
    have hw : v ∈ w.support := w.support_toPath_subset_support hv
    exact hd _ _ (i.succAbove_ne j).symm v (sub v (by simpa [w] using hw)) (by simpa using hj)


/-- For a single new edge, a disjoint endpoint path and old packing
conversely give a packing with one additional cycle. -/
theorem activate (le : G ≤ Q) (new : Q.Adj x y) (missing : ¬ G.Adj x y)
    {k : ℕ} (p : G.Walk y x) (hp : p.IsPath)
    (c : Fin k → Σ v : V, G.Walk v v)
    (hc : ∀ i, (c i).2.IsCycle)
    (sep : ∀ i j, i ≠ j → ∀ v ∈ (c i).2.support, v ∉ (c j).2.support)
    (dis : ∀ i, ∀ v ∈ p.support, v ∉ (c i).2.support) :
    HasCyclePacking Q (k+1) := by
  let loop := (p.mapLe le).cons new
  have hloop : loop.IsCycle := by
    apply (Walk.cons_isCycle_iff _ _).mpr
    refine ⟨hp.mapLe le, ?_⟩
    rw [Walk.edges_mapLe_eq_edges]
    exact fun h => missing (p.adj_of_mem_edges h)
  refine ⟨Fin.cases ⟨x,loop⟩ (fun j => ⟨(c j).1, (c j).2.mapLe le⟩), ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hloop
    · exact (hc j).mapLe le
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => (h rfl).elim
      · intro _ v hv
        change v ∈ loop.support at hv
        simp only [loop, Walk.support_cons, Walk.support_mapLe_eq_support, List.mem_cons] at hv
        have hv' : v ∈ p.support := hv.elim (fun eq => eq.symm ▸ p.end_mem_support) id
        simpa using dis j v hv'
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro _ v hv hv'
        change v ∈ loop.support at hv'
        simp only [loop, Walk.support_cons, Walk.support_mapLe_eq_support, List.mem_cons] at hv'
        have hv'' : v ∈ p.support := hv'.elim (fun eq => eq.symm ▸ p.end_mem_support) id
        exact dis i v hv'' (by simpa using hv)
      · intro ne v hi hj
        exact sep i j (fun he => ne (by rw [he])) v (by simpa using hi) (by simpa using hj)

end JonesSingleEdge
