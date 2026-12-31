import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace JonesThreeTerminalChoices

/-- There are three possible unordered terminal pairs. Two nonempty,
disjoint sets of active pairs cannot both contain two pairs. -/
theorem some_active_singleton (A B : Finset (Fin 3))
    (hnA : A.Nonempty) (hnB : B.Nonempty) (h : Disjoint A B) :
    A.card = 1 ∨ B.card = 1 := by
  have hc := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint h] at hc
  simp only [Fintype.card_fin] at hc
  have ha := Finset.card_pos.mpr hnA
  have hb := Finset.card_pos.mpr hnB
  omega

/-- If each terminal can raise exactly one family, and opposite raises at
distinct terminals are incompatible, all raises occur on one side. -/
theorem raises_same_side (left right : Fin 3 → Prop)
    (choice : ∀ v, left v ∨ right v)
    (exclusive : ∀ v, ¬(left v ∧ right v))
    (opposite : ∀ v w, v ≠ w → ¬(left v ∧ right w)) :
    (∀ v, left v) ∨ (∀ v, right v) := by
  classical
  by_cases h : ∃ v, left v
  · left
    obtain ⟨v, hv⟩ := h
    intro w
    rcases choice w with hw|hw
    · exact hw
    · by_cases e : v = w
      · exact False.elim (exclusive v ⟨hv, e ▸ hw⟩)
      · exact False.elim (opposite v w e ⟨hv, hw⟩)
  · right
    intro w
    exact (choice w).resolve_left (fun hw => h ⟨w, hw⟩)

/-- The budget for deleting every shared terminal succeeds if the
packing number exceeds the sum of exclusive packings by at least two. -/
theorem three_terminal_budget (p a b : ℕ) (h : a+b+2 ≤ p) :
    2*a+2*b+3 ≤ 2*p := by omega

/-- Replacing the extra hub by one separator vertex costs at most the
removed hub, which is already counted in that side's feedback set. -/
theorem hub_budget (a b x y z : ℕ)
    (hx : x ≤ 2*a) (hy : y ≤ 2*b) (hz : z ≤ 1) (hremoved : 1 ≤ x) :
    (x-1)+y+z ≤ 2*(a+b) := by omega

#print axioms some_active_singleton
#print axioms raises_same_side
#print axioms three_terminal_budget
#print axioms hub_budget

end JonesThreeTerminalChoices
