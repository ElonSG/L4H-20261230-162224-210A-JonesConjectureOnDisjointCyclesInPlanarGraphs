import Gluing

namespace JonesGluing
open SimpleGraph
variable {V : Type} {G H : SimpleGraph V}

private def side (H : SimpleGraph V) (s : Set V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ u ∈ s ∧ v ∈ s
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem side_support {s : Set V} :
    (side H s).support ⊆ H.support ∩ s := by
  rintro u ⟨v, e⟩
  exact ⟨e.1.mem_support_left,e.2.1⟩

private theorem side_le {s : Set V} : side H s ≤ H := fun _ _ h => h.1

/-- In the three-terminal case the only possible nontrivial contacts
can differ on the two sides, for example xy on the left and xz on the right.
Split the right side at the component of y before gluing. -/
theorem two_links (g : G.IsAcyclic) (h : H.IsAcyclic) (y : V)
    (contacts : ∀ a ∈ G.support, a ∈ H.support → H.Reachable y a → a = y)
    (split : ∀ a ∈ G.support, a ∈ H.support → a ≠ y →
      ∀ b ∈ G.support, b ∈ H.support → b ≠ y → G.Reachable a b → a = b) :
    (G ⊔ H).IsAcyclic := by
  let s : Set V := {a | H.Reachable y a}
  let H₁ := side H s
  let H₂ := side H sᶜ
  have eq : H₁ ⊔ H₂ = H := by
    ext a b
    constructor
    · rintro (e|e) <;> exact e.1
    · intro e
      by_cases ha : H.Reachable y a
      · exact Or.inl ⟨e,ha,ha.trans e.reachable⟩
      · exact Or.inr ⟨e,ha,fun hb => ha (hb.trans e.symm.reachable)⟩
  have first : (H₂ ⊔ G).IsAcyclic := by
    apply forest_union (h.anti side_le) g
    intro a ha b hb r
    obtain ⟨ha₁,ha₂⟩ := side_support ha
    obtain ⟨hb₁,hb₂⟩ := side_support hb
    by_cases ne : a = b
    · exact ne
    have haG : a ∈ G.support := by
      obtain ⟨p,hp⟩ := r.exists_isPath
      cases p with
      | nil => exact (ne rfl).elim
      | cons e _ => exact e.mem_support_left
    have hbG : b ∈ G.support := by
      obtain ⟨p,hp⟩ := r.symm.exists_isPath
      cases p with
      | nil => exact (ne rfl).elim
      | cons e _ => exact e.mem_support_left
    exact split a haG ha₁ (fun u => ha₂ (u ▸ SimpleGraph.Reachable.rfl))
      b hbG hb₁ (fun u => hb₂ (u ▸ SimpleGraph.Reachable.rfl)) r
  have second : ((H₂ ⊔ G) ⊔ H₁).IsAcyclic := by
    apply forest_union first (h.anti side_le)
    intro a ha b hb r
    by_cases ne : a = b
    · exact ne
    have a₁ : a ∈ H₁.support := by
      obtain ⟨p,hp⟩ := r.exists_isPath
      cases p with
      | nil => exact (ne rfl).elim
      | cons e _ => exact e.mem_support_left
    have b₁ : b ∈ H₁.support := by
      obtain ⟨p,hp⟩ := r.symm.exists_isPath
      cases p with
      | nil => exact (ne rfl).elim
      | cons e _ => exact e.mem_support_left
    have only : ∀ u ∈ (H₂ ⊔ G).support, u ∈ H₁.support → u = y := by
      rintro u ⟨w,e⟩ h1
      obtain ⟨hs,hy⟩ := side_support h1
      rcases e with e | e
      · exact (e.2.1 hy).elim
      · exact contacts u e.mem_support_left hs hy
    exact (only a ha a₁).trans (only b hb b₁).symm
  rw [sup_comm H₂, sup_assoc, sup_comm H₂, eq] at second
  exact second


private theorem support_of_reach {a b : V} (r : G.Reachable a b) (ne : a ≠ b) :
    a ∈ G.support := by
  obtain ⟨p,_⟩ := r.exists_isPath
  cases p with
  | nil => exact (ne rfl).elim
  | cons e _ => exact e.mem_support_left

private theorem separated {x y z : V}
    (s : G.support ∩ H.support ⊆ ({x,y,z} : Set V))
    (xy : ¬ H.Reachable x y) (xz : ¬ H.Reachable x z) (yz : ¬ H.Reachable y z)
    (g : G.IsAcyclic) (h : H.IsAcyclic) : (G ⊔ H).IsAcyclic := by
  apply forest_union g h
  intro a ha b hb r
  by_cases ne : a = b
  · exact ne
  have ea := s ⟨ha,support_of_reach r ne⟩
  have eb := s ⟨hb,support_of_reach r.symm (fun e => ne e.symm)⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ea eb
  rcases ea with rfl|rfl|rfl <;> rcases eb with rfl|rfl|rfl
  all_goals first | rfl | exact (xy r).elim | exact (xy r.symm).elim |
    exact (xz r).elim | exact (xz r.symm).elim | exact (yz r).elim | exact (yz r.symm).elim

private theorem isolated {x y z : V}
    (s : G.support ∩ H.support ⊆ ({x,y,z} : Set V))
    (xy : ¬ H.Reachable x y) (xz : ¬ H.Reachable x z) (yz : ¬ G.Reachable y z)
    (g : G.IsAcyclic) (h : H.IsAcyclic) : (G ⊔ H).IsAcyclic := by
  apply two_links g h x
  · intro a ha hb r
    have ea := s ⟨ha,hb⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ea
    rcases ea with rfl|rfl|rfl
    · rfl
    · exact (xy r).elim
    · exact (xz r).elim
  · intro a ha hb ne b hc hd ne' r
    have ea := s ⟨ha,hb⟩
    have eb := s ⟨hc,hd⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ea eb
    rcases ea with rfl|rfl|rfl <;> rcases eb with rfl|rfl|rfl
    all_goals first | rfl | contradiction | exact (yz r.symm).elim

/-- At most three shared vertices suffice for the common-pair test.
For four, the alternating sides of a four-cycle give a counterexample. -/
theorem no_common_pair (g : G.IsAcyclic) (h : H.IsAcyclic)
    (x y z : V) (hx : x ≠ y) (hy : y ≠ z) (hz : x ≠ z)
    (sub : G.support ∩ H.support ⊆ ({x,y,z} : Set V))
    (sep : ∀ a ∈ ({x,y,z} : Set V), ∀ b ∈ ({x,y,z} : Set V),
      G.Reachable a b → H.Reachable a b → a = b) :
    (G ⊔ H).IsAcyclic := by
  classical
  have pair : ∀ u v w : V, u ≠ v → v ≠ w → u ≠ w →
      ({u,v,w} : Set V) = {x,y,z} → G.Reachable u v → (G ⊔ H).IsAcyclic := by
    intro u v w huv hvw huw ht r
    have hu : u ∈ ({x,y,z} : Set V) := by rw [← ht]; simp
    have hv : v ∈ ({x,y,z} : Set V) := by rw [← ht]; simp
    have hw : w ∈ ({x,y,z} : Set V) := by rw [← ht]; simp
    have h₀ : ¬ H.Reachable u v := fun e => huv (sep u hu v hv r e)
    have ss : G.support ∩ H.support ⊆ ({u,v,w} : Set V) := ht.symm ▸ sub
    by_cases h₁ : H.Reachable u w
    · have h₂ : ¬ H.Reachable v w := fun e => h₀ (h₁.trans e.symm)
      exact isolated (x := v) (y := u) (z := w) (by rw [Set.insert_comm v u]; exact ss)
        (fun e => h₀ e.symm) h₂ (fun e => huw (sep u hu w hw e h₁)) g h
    by_cases h₂ : H.Reachable v w
    · exact isolated ss h₀ h₁ (fun e => hvw (sep v hv w hw e h₂)) g h
    exact separated ss h₀ h₁ h₂ g h
  by_cases hxy : G.Reachable x y
  · exact pair x y z hx hy hz rfl hxy
  by_cases hxz : G.Reachable x z
  · exact pair x z y hz hy.symm hx (by ext; simp; tauto) hxz
  by_cases hyz : G.Reachable y z
  · exact pair y z x hy hz.symm hx.symm (by ext; simp; tauto) hyz
  rw [sup_comm]
  exact separated (by rw [Set.inter_comm]; exact sub) hxy hxz hyz h g

end JonesGluing
