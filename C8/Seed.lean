module

public import C8.Model

@[expose] public section

namespace C8

def H15 : Edges :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4),
   (1, 0), (1, 3), (1, 4),
   (2, 0), (2, 2),
   (3, 0), (3, 1),
   (4, 3), (4, 5),
   (5, 4)]

theorem h15_length : H15.length = 15 := rfl

theorem h15_nodup : H15.Nodup := by decide

theorem h15_bounds : Bounded H15 6 6 := by
  intro a b h
  have hh (e : Nat × Nat) (he : e ∈ H15) : e.1 < 6 ∧ e.2 < 6 := by
    simp only [H15, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact hh (a,b) h

theorem h15_left_leaf (b : Nat) : E H15 5 b ↔ b = 4 := by
  simp [E,H15]

theorem h15_right_leaf (a : Nat) : E H15 a 5 ↔ a = 4 := by
  simp [E,H15]

private def quad (a b c d : Nat) (i : Fin 4) : Nat :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private theorem quadDistinct (a b c d : Nat)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Distinct (quad a b c d) := by
  intro i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    intro he
  all_goals first | rfl | simp [quad,hab,hac,had,hbc,hbd,hcd,Ne.symm hab,Ne.symm hac,Ne.symm had,Ne.symm hbc,Ne.symm hbd,Ne.symm hcd] at he

private theorem checkedPath (a p b q c r d s : Nat)
    (hl : Distinct (quad a b c d)) (hr : Distinct (quad p q r s))
    (h0 : E H15 a p) (h1 : E H15 b p)
    (h2 : E H15 b q) (h3 : E H15 c q)
    (h4 : E H15 c r) (h5 : E H15 d r)
    (h6 : E H15 d s) : Path H15 a s := by
  refine ⟨quad a b c d, quad p q r s, rfl, rfl, hl, hr, ?_, ?_⟩
  · intro i
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact h0
    · exact h2
    · exact h4
    · exact h6
  · intro i hi
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact h1
    · exact h3
    · exact h5
    · exact False.elim (hi rfl)

theorem h15_path_0_5 : Path H15 0 5 := by
  apply checkedPath 0 1 3 0 1 3 4 5
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_1_1 : Path H15 1 1 := by
  apply checkedPath 1 3 0 2 2 0 3 1
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_1_2 : Path H15 1 2 := by
  apply checkedPath 1 3 0 1 3 0 2 2
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_1_5 : Path H15 1 5 := by
  apply checkedPath 1 0 2 2 0 3 4 5
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_2_1 : Path H15 2 1 := by
  apply checkedPath 2 2 0 3 1 0 3 1
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_2_3 : Path H15 2 3 := by
  apply checkedPath 2 2 0 1 3 0 1 3
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_2_4 : Path H15 2 4 := by
  apply checkedPath 2 2 0 1 3 0 1 4
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_2_5 : Path H15 2 5 := by
  apply checkedPath 2 0 0 4 1 3 4 5
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_3_2 : Path H15 3 2 := by
  apply checkedPath 3 1 0 3 1 0 2 2
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_3_3 : Path H15 3 3 := by
  apply checkedPath 3 1 0 2 2 0 1 3
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_3_4 : Path H15 3 4 := by
  apply checkedPath 3 1 0 2 2 0 1 4
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_3_5 : Path H15 3 5 := by
  apply checkedPath 3 0 0 4 1 3 4 5
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_4_0 : Path H15 4 0 := by
  apply checkedPath 4 3 1 4 0 1 3 0
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_4_1 : Path H15 4 1 := by
  apply checkedPath 4 3 0 2 2 0 3 1
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_4_2 : Path H15 4 2 := by
  apply checkedPath 4 3 0 1 3 0 2 2
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_4_4 : Path H15 4 4 := by
  apply checkedPath 4 3 0 1 3 0 1 4
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_5_0 : Path H15 5 0 := by
  apply checkedPath 5 4 1 3 0 1 3 0
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_5_1 : Path H15 5 1 := by
  apply checkedPath 5 4 0 2 2 0 3 1
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_5_2 : Path H15 5 2 := by
  apply checkedPath 5 4 0 1 3 0 2 2
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_5_3 : Path H15 5 3 := by
  apply checkedPath 5 4 0 1 3 0 1 3
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_path_5_5 : Path H15 5 5 := by
  apply checkedPath 5 4 0 0 1 3 4 5
  all_goals first | (apply quadDistinct <;> decide) | decide

theorem h15_witnesses : Witnesses H15 6 6 := by
  intro a b ha hb he
  have aa : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  have bb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
  rcases aa with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (he (by decide))
  · exact False.elim (he (by decide))
  · exact False.elim (he (by decide))
  · exact False.elim (he (by decide))
  · exact False.elim (he (by decide))
  · exact h15_path_0_5
  · exact False.elim (he (by decide))
  · exact h15_path_1_1
  · exact h15_path_1_2
  · exact False.elim (he (by decide))
  · exact False.elim (he (by decide))
  · exact h15_path_1_5
  · exact False.elim (he (by decide))
  · exact h15_path_2_1
  · exact False.elim (he (by decide))
  · exact h15_path_2_3
  · exact h15_path_2_4
  · exact h15_path_2_5
  · exact False.elim (he (by decide))
  · exact False.elim (he (by decide))
  · exact h15_path_3_2
  · exact h15_path_3_3
  · exact h15_path_3_4
  · exact h15_path_3_5
  · exact h15_path_4_0
  · exact h15_path_4_1
  · exact h15_path_4_2
  · exact False.elim (he (by decide))
  · exact h15_path_4_4
  · exact False.elim (he (by decide))
  · exact h15_path_5_0
  · exact h15_path_5_1
  · exact h15_path_5_2
  · exact h15_path_5_3
  · exact False.elim (he (by decide))
  · exact h15_path_5_5

end C8