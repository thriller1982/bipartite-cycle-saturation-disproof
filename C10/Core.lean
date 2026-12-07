module

public import C10.Seed

@[expose] public section

namespace C10

private theorem rightBound21 {a b : Nat} (h : E H21 a b) : b ≤ 6 := by
  simp [E, H21] at h
  omega

private theorem h21_row_five {b : Nat} (h : E H21 5 b) : b = 5 := by
  simpa [E, H21] using h

private theorem h21_column_two {a : Nat} (h : E H21 a 2) : a = 1 := by
  simpa [E, H21] using h

private theorem h21_row_one {b : Nat} (h : E H21 1 b) : b = 2 ∨ b = 4 := by
  simpa [E, H21] using h

/-- After removing the leaves, the remaining right vertices except 0 and 6
have at most one neighbor besides the common left neighbor 6. -/
private theorem needs_hub {a a' b : Nat} (h : E H21 a b) (h' : E H21 a' b)
    (diff : a ≠ a') (na1 : a ≠ 1) (na5 : a ≠ 5) (na1' : a' ≠ 1) (na5' : a' ≠ 5)
    (nb0 : b ≠ 0) (nb2 : b ≠ 2) (nb6 : b ≠ 6) : a = 6 ∨ a' = 6 := by
  have bound := rightBound21 h
  have label : b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
  rcases label with rfl | rfl | rfl | rfl <;> simp [E, H21] at h h' <;> omega

/-- On the five-slot cycle, the three right slots not using left slot i. -/
private theorem outer_slots (i : Fin 5) :
    let a := next i
    let b := next a
    let c := next b
    a ≠ i ∧ a ≠ prev i ∧ b ≠ i ∧ b ≠ prev i ∧ c ≠ i ∧ c ≠ prev i ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rcases fin5_cases i with h | h | h | h | h <;> subst i <;> decide

private theorem three_slots_two_labels (v : Fin 5 → Nat) (hv : Distinct v)
    {a b c : Fin 5} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : v a = 0 ∨ v a = 6) (hb : v b = 0 ∨ v b = 6)
    (hc : v c = 0 ∨ v c = 6) : False := by
  have eab : v a ≠ v b := fun h => ab (hv a b h)
  have eac : v a ≠ v c := fun h => ac (hv a c h)
  have ebc : v b ≠ v c := fun h => bc (hv b c h)
  omega

/-- Structural exclusion: delete a leaf, then its surviving degree-one
neighbor, and count the right slots not incident with the unique left hub. -/
theorem h21_free : Free H21 := by
  rintro ⟨u, v, hu, hv, e, en⟩
  have ep (i : Fin 5) : E H21 (u i) (v (prev i)) := by
    simpa only [next_prev] using en (prev i)
  have prev_ne (i : Fin 5) : prev i ≠ i := by
    intro h
    exact next_ne_self (prev i) ((next_prev i).trans h.symm)
  have ul5 (i : Fin 5) : u i ≠ 5 := by
    intro h
    have ea := e i
    have eb := ep i
    rw [h] at ea eb
    exact prev_ne i (hv (prev i) i ((h21_row_five eb).trans (h21_row_five ea).symm))
  have vl2 (i : Fin 5) : v i ≠ 2 := by
    intro h
    have ea := e i
    have eb := en i
    rw [h] at ea eb
    exact next_ne_self i
      (hu (next i) i ((h21_column_two eb).trans (h21_column_two ea).symm))
  have ul1 (i : Fin 5) : u i ≠ 1 := by
    intro h
    have ea := e i
    have eb := ep i
    rw [h] at ea eb
    have a4 := (h21_row_one ea).resolve_left (vl2 i)
    have b4 := (h21_row_one eb).resolve_left (vl2 (prev i))
    exact prev_ne i (hv (prev i) i (b4.trans a4.symm))
  have hub_or_public (i : Fin 5) :
      v i = 0 ∨ v i = 6 ∨ u i = 6 ∨ u (next i) = 6 := by
    by_cases h0 : v i = 0
    · exact Or.inl h0
    by_cases h6 : v i = 6
    · exact Or.inr (Or.inl h6)
    have un : u i ≠ u (next i) := fun h => next_ne_self i (hu i (next i) h).symm
    exact Or.inr (Or.inr (needs_hub (e i) (en i) un (ul1 i) (ul5 i)
      (ul1 (next i)) (ul5 (next i)) h0 (vl2 i) h6))
  by_cases has : ∃ i : Fin 5, u i = 6
  · obtain ⟨i, hi⟩ := has
    have public_right (j : Fin 5) (ji : j ≠ i) (jp : j ≠ prev i) : v j = 0 ∨ v j = 6 := by
      rcases hub_or_public j with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (ji (hu j i (h.trans hi.symm))).elim
      · have kj := hu (next j) i (h.trans hi.symm)
        exact (jp ((prev_next j).symm.trans (congrArg prev kj))).elim
    obtain ⟨a1, a2, b1, b2, c1, c2, ab, ac, bc⟩ := outer_slots i
    exact three_slots_two_labels v hv ab ac bc
      (public_right _ a1 a2) (public_right _ b1 b2) (public_right _ c1 c2)
  · have public_right (i : Fin 5) : v i = 0 ∨ v i = 6 := by
      rcases hub_or_public i with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (has ⟨i, h⟩).elim
      · exact (has ⟨next i, h⟩).elim
    exact three_slots_two_labels v hv (by decide : (0 : Fin 5) ≠ 1)
      (by decide : (0 : Fin 5) ≠ 2) (by decide : (1 : Fin 5) ≠ 2)
      (public_right 0) (public_right 1) (public_right 2)

end C10
