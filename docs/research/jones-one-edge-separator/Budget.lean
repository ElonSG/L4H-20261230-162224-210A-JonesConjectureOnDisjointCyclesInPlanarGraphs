import Mathlib.Tactic

namespace JonesSingleEdge

/-- Preserving the packing number after deleting two terminals makes
a chosen singleton raise at least one side. The raises then agree. -/
theorem singleton_raises (L R : Fin 3 → Prop)
    (some : ∀ i, L i ∨ R i)
    (cross : ∀ i j, i ≠ j → L i → R j → False) :
    ((∀ i, L i) ∧ (∀ i, ¬ R i)) ∨ ((∀ i, R i) ∧ (∀ i, ¬ L i)) := by
  classical
  have other (i : Fin 3) : ∃ j : Fin 3, j ≠ i :=
    ⟨i+1, by fin_cases i <;> decide⟩
  have single (i : Fin 3) (hl : L i) (hr : R i) : False := by
    obtain ⟨j,hj⟩ := other i
    rcases some j with hj'|hj'
    · exact cross j i hj hj' hr
    · exact cross i j (Ne.symm hj) hl hj'
  by_cases hasL : ∃ i, L i
  · left
    obtain ⟨i,hi⟩ := hasL
    have noR (j : Fin 3) (h : R j) : False := by
      by_cases hj : i = j
      · subst j
        exact single i hi h
      · exact cross i j hj hi h
    exact ⟨fun j => (some j).resolve_right (noR j), noR⟩
  · right
    exact ⟨fun j => (some j).resolve_left fun h => hasL ⟨j,h⟩, fun j h => hasL ⟨j,h⟩⟩

/-- An excluded terminal contributes the additional packed cycle. -/
theorem proper_subset_budget (a b p c : ℕ) (hp : p = a+b+1)
    (h : a+1+c ≤ p) (hb : b ≤ c) : c = b := by omega

/-- If the contracted vertex is deleted, replacing it by all three
terminals costs at most two more vertices. -/
theorem replace_by_separator (a b c d : ℕ) (hc : c ≤ 2*a)
    (hd : 0 < d) (h : d ≤ 2*b) : c+(d-1)+3 ≤ 2*(a+b+1) := by omega

end JonesSingleEdge
