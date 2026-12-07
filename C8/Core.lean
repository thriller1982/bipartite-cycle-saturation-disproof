module

public import C8.Seed

@[expose] public section

namespace C8

private theorem leftBound {a b : Nat} (h : E H15 a b) : a ≤ 5 := by
  simp [E, H15] at h
  omega

private theorem rowFive {b : Nat} (h : E H15 5 b) : b = 4 := by
  simpa [E, H15] using h

private theorem colFive {a : Nat} (h : E H15 a 5) : a = 4 := by
  simpa [E, H15] using h

private theorem rowFour {b : Nat} (h : E H15 4 b) : b = 3 ∨ b = 5 := by
  simpa [E, H15] using h

private theorem rowTwo {b : Nat} (h : E H15 2 b) : b = 0 ∨ b = 2 := by
  simpa [E, H15] using h

private theorem rowThree {b : Nat} (h : E H15 3 b) : b = 0 ∨ b = 1 := by
  simpa [E, H15] using h

private theorem colTwo {a : Nat} (h : E H15 a 2) : a = 0 ∨ a = 2 := by
  simpa [E, H15] using h

private theorem colOne {a : Nat} (h : E H15 a 1) : a = 0 ∨ a = 3 := by
  simpa [E, H15] using h

private theorem prev_ne (i : Fin 4) : prev i ≠ i := by
  intro h
  exact next_ne_self (prev i) ((next_prev i).trans h.symm)

private theorem outer_slots_ne (i : Fin 4) : prev i ≠ next (next i) := by
  rcases fin4_cases i with h | h | h | h <;> subst i <;> decide

/-- A nonzero right neighbor of left 2 or 3 can connect onward only to left 0. -/
private theorem outward_zero {a r x : Nat} (ha : a = 2 ∨ a = 3)
    (ear : E H15 a r) (er : r ≠ 0) (exr : E H15 x r) (ex : x ≠ a) :
    x = 0 := by
  rcases ha with h | h
  · subst a
    have r2 := (rowTwo ear).resolve_left er
    subst r
    exact (colTwo exr).resolve_right ex
  · subst a
    have r1 := (rowThree ear).resolve_left er
    subst r
    exact (colOne exr).resolve_right ex

/-- Structural exclusion, using only degree-one vertices and forced local edges. -/
theorem h15_free : Free H15 := by
  rintro ⟨u, v, hu, hv, e, en⟩
  have ep (i : Fin 4) : E H15 (u i) (v (prev i)) := by
    simpa only [next_prev] using en (prev i)
  have ul (i : Fin 4) : u i ≠ 5 := by
    intro h
    have ea := e i
    have eb := ep i
    rw [h] at ea eb
    exact prev_ne i (hv (prev i) i ((rowFive eb).trans (rowFive ea).symm))
  have vl (i : Fin 4) : v i ≠ 5 := by
    intro h
    have ea := e i
    have eb := en i
    rw [h] at ea eb
    exact next_ne_self i (hu (next i) i ((colFive eb).trans (colFive ea).symm))
  have ub (i : Fin 4) : u i < 4 := by
    have bound := leftBound (e i)
    have not5 := ul i
    have not4 : u i ≠ 4 := by
      intro h
      have ea := e i
      have eb := ep i
      rw [h] at ea eb
      have a3 := (rowFour ea).resolve_right (vl i)
      have b3 := (rowFour eb).resolve_right (vl (prev i))
      exact prev_ne i (hv (prev i) i (b3.trans a3.symm))
    omega
  have left_all (a : Nat) (ab : a < 4) : ∃ i : Fin 4, u i = a := by
    by_cases h : ∃ i : Fin 4, u i = a
    · exact h
    · have hnot (i : Fin 4) : u i ≠ a := fun hi => h ⟨i, hi⟩
      have h0 := ub 0
      have h1 := ub 1
      have h2 := ub 2
      have h3 := ub 3
      have n0 := hnot 0
      have n1 := hnot 1
      have n2 := hnot 2
      have n3 := hnot 3
      have ne01 : u 0 ≠ u 1 := fun hh => (by decide : (0 : Fin 4) ≠ 1) (hu 0 1 hh)
      have ne02 : u 0 ≠ u 2 := fun hh => (by decide : (0 : Fin 4) ≠ 2) (hu 0 2 hh)
      have ne03 : u 0 ≠ u 3 := fun hh => (by decide : (0 : Fin 4) ≠ 3) (hu 0 3 hh)
      have ne12 : u 1 ≠ u 2 := fun hh => (by decide : (1 : Fin 4) ≠ 2) (hu 1 2 hh)
      have ne13 : u 1 ≠ u 3 := fun hh => (by decide : (1 : Fin 4) ≠ 3) (hu 1 3 hh)
      have ne23 : u 2 ≠ u 3 := fun hh => (by decide : (2 : Fin 4) ≠ 3) (hu 2 3 hh)
      omega
  have touching_zero (i : Fin 4) (hi : u i = 2 ∨ u i = 3) :
      ∃ j : Fin 4, v j = 0 ∧ (i = j ∨ i = next j) := by
    by_cases a : v i = 0
    · exact ⟨i, a, Or.inl rfl⟩
    · have p0 : v (prev i) = 0 := by
        have ea := e i
        have eb := ep i
        have distinct : v (prev i) ≠ v i := fun hh => prev_ne i (hv (prev i) i hh)
        rcases hi with h | h
        · rw [h] at ea eb
          have h2 := (rowTwo ea).resolve_left a
          exact (rowTwo eb).resolve_right (fun k => distinct (k.trans h2.symm))
        · rw [h] at ea eb
          have h1 := (rowThree ea).resolve_left a
          exact (rowThree eb).resolve_right (fun k => distinct (k.trans h1.symm))
      exact ⟨prev i, p0, Or.inr (next_prev i).symm⟩
  have impossible (i : Fin 4) (hz : v i = 0)
      (hl : u i = 2 ∨ u i = 3) (hr : u (next i) = 2 ∨ u (next i) = 3) :
      False := by
    have hp : v (prev i) ≠ 0 := fun h =>
      prev_ne i (hv (prev i) i (h.trans hz.symm))
    have hn : v (next i) ≠ 0 := fun h =>
      next_ne_self i (hv (next i) i (h.trans hz.symm))
    have hul : u (prev i) ≠ u i := fun q => prev_ne i (hu (prev i) i q)
    have hur : u (next (next i)) ≠ u (next i) := fun q =>
      next_ne_self (next i) (hu (next (next i)) (next i) q)
    have left := outward_zero hl (ep i) hp (e (prev i)) hul
    have right := outward_zero hr (e (next i)) hn (en (next i)) hur
    exact outer_slots_ne i (hu (prev i) (next (next i)) (left.trans right.symm))
  obtain ⟨i2, h2⟩ := left_all 2 (by decide)
  obtain ⟨i3, h3⟩ := left_all 3 (by decide)
  have i23 : i2 ≠ i3 := by
    intro q
    rw [q, h3] at h2
    omega
  obtain ⟨j2, z2, adj2⟩ := touching_zero i2 (Or.inl h2)
  obtain ⟨j3, z3, adj3⟩ := touching_zero i3 (Or.inr h3)
  have jeq : j2 = j3 := hv j2 j3 (z2.trans z3.symm)
  subst j3
  rcases adj2 with a2 | a2 <;> rcases adj3 with a3 | a3
  · exact i23 (a2.trans a3.symm)
  · exact impossible j2 z2 (Or.inl (a2 ▸ h2)) (Or.inr (a3 ▸ h3))
  · exact impossible j2 z2 (Or.inr (a3 ▸ h3)) (Or.inl (a2 ▸ h2))
  · exact i23 (a2.trans a3.symm)

end C8
