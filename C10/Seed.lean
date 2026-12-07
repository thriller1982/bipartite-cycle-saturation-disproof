module

public import C10.Model

@[expose] public section

namespace C10

def H21 : Edges :=
  [(0, 0), (0, 4), (0, 6),
   (1, 2), (1, 4),
   (2, 0), (2, 3), (2, 6),
   (3, 0), (3, 5), (3, 6),
   (4, 0), (4, 1), (4, 6),
   (5, 5),
   (6, 0), (6, 1), (6, 3), (6, 4), (6, 5), (6, 6)]

theorem h21_length : H21.length = 21 := rfl

theorem h21_nodup : H21.Nodup := by decide

theorem h21_bounds : Bounded H21 7 7 := by
  intro a b h
  have hh (e : Nat × Nat) (he : e ∈ H21) : e.1 < 7 ∧ e.2 < 7 := by
    simp only [H21, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact hh (a,b) h

theorem h21_left_leaf (b : Nat) : E H21 5 b ↔ b = 5 := by
  simp [E,H21]

theorem h21_right_leaf (a : Nat) : E H21 a 2 ↔ a = 1 := by
  simp [E,H21]

private def quint (a b c d e : Nat) (i : Fin 5) : Nat :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

private theorem quintDistinct (a b c d e : Nat)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    Distinct (quint a b c d e) := by
  intro i j
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    intro he
  all_goals first | rfl | simp [quint, show (3 : Fin 5).val = 3 from rfl, hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde,
    Ne.symm hab,Ne.symm hac,Ne.symm had,Ne.symm hae,Ne.symm hbc,Ne.symm hbd,Ne.symm hbe,Ne.symm hcd,Ne.symm hce,Ne.symm hde] at he

private theorem checkedPath (a p b q c r d s e t : Nat)
    (hl : Distinct (quint a b c d e)) (hr : Distinct (quint p q r s t))
    (h0 : E H21 a p) (h1 : E H21 b p)
    (h2 : E H21 b q) (h3 : E H21 c q)
    (h4 : E H21 c r) (h5 : E H21 d r)
    (h6 : E H21 d s) (h7 : E H21 e s)
    (h8 : E H21 e t) : Path H21 a t := by
  refine ⟨quint a b c d e, quint p q r s t, rfl, rfl, hl, hr, ?_, ?_⟩
  · intro i
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h2
    · exact h4
    · exact h6
    · exact h8
  · intro i hi
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h3
    · exact h5
    · exact h7
    · exact False.elim (hi rfl)

theorem h21_path_0_1 : Path H21 0 1 := by
  apply checkedPath 0 0 2 3 6 5 3 6 4 1
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_0_2 : Path H21 0 2 := by
  apply checkedPath 0 0 2 6 3 5 6 4 1 2
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_0_3 : Path H21 0 3 := by
  apply checkedPath 0 0 3 5 6 1 4 6 2 3
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_0_5 : Path H21 0 5 := by
  apply checkedPath 0 0 2 3 6 1 4 6 3 5
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_1_0 : Path H21 1 0 := by
  apply checkedPath 1 4 0 6 2 3 6 1 4 0
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_1_1 : Path H21 1 1 := by
  apply checkedPath 1 4 0 0 2 3 6 6 4 1
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_1_3 : Path H21 1 3 := by
  apply checkedPath 1 4 0 0 2 6 3 5 6 3
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_1_5 : Path H21 1 5 := by
  apply checkedPath 1 4 0 0 2 3 6 6 3 5
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_1_6 : Path H21 1 6 := by
  apply checkedPath 1 4 0 0 2 3 6 1 4 6
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_2_1 : Path H21 2 1 := by
  apply checkedPath 2 0 0 4 6 5 3 6 4 1
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_2_2 : Path H21 2 2 := by
  apply checkedPath 2 0 0 6 3 5 6 4 1 2
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_2_4 : Path H21 2 4 := by
  apply checkedPath 2 0 3 5 6 1 4 6 0 4
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_2_5 : Path H21 2 5 := by
  apply checkedPath 2 0 0 4 6 1 4 6 3 5
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_3_1 : Path H21 3 1 := by
  apply checkedPath 3 0 0 4 6 3 2 6 4 1
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_3_2 : Path H21 3 2 := by
  apply checkedPath 3 0 0 6 2 3 6 4 1 2
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_3_3 : Path H21 3 3 := by
  apply checkedPath 3 0 0 4 6 1 4 6 2 3
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_3_4 : Path H21 3 4 := by
  apply checkedPath 3 0 2 3 6 1 4 6 0 4
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_4_2 : Path H21 4 2 := by
  apply checkedPath 4 0 0 6 2 3 6 4 1 2
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_4_3 : Path H21 4 3 := by
  apply checkedPath 4 0 0 4 6 5 3 6 2 3
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_4_4 : Path H21 4 4 := by
  apply checkedPath 4 0 2 3 6 5 3 6 0 4
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_4_5 : Path H21 4 5 := by
  apply checkedPath 4 0 0 4 6 3 2 6 3 5
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_5_0 : Path H21 5 0 := by
  apply checkedPath 5 5 3 6 0 4 6 1 4 0
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_5_1 : Path H21 5 1 := by
  apply checkedPath 5 5 3 0 0 4 6 6 4 1
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_5_2 : Path H21 5 2 := by
  apply checkedPath 5 5 3 0 0 6 6 4 1 2
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_5_3 : Path H21 5 3 := by
  apply checkedPath 5 5 3 0 0 4 6 6 2 3
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_5_4 : Path H21 5 4 := by
  apply checkedPath 5 5 3 0 0 6 2 3 6 4
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_5_6 : Path H21 5 6 := by
  apply checkedPath 5 5 3 0 0 4 6 1 4 6
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_path_6_2 : Path H21 6 2 := by
  apply checkedPath 6 1 4 0 2 6 0 4 1 2
  all_goals first | (apply quintDistinct <;> decide) | decide

theorem h21_witnesses : Witnesses H21 7 7 := by
  intro a b ha hb he
  have aa : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
  have bb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
  rcases aa with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (he (by decide))
  · exact h21_path_0_1
  · exact h21_path_0_2
  · exact h21_path_0_3
  · exact False.elim (he (by decide))
  · exact h21_path_0_5
  · exact False.elim (he (by decide))
  · exact h21_path_1_0
  · exact h21_path_1_1
  · exact False.elim (he (by decide))
  · exact h21_path_1_3
  · exact False.elim (he (by decide))
  · exact h21_path_1_5
  · exact h21_path_1_6
  · exact False.elim (he (by decide))
  · exact h21_path_2_1
  · exact h21_path_2_2
  · exact False.elim (he (by decide))
  · exact h21_path_2_4
  · exact h21_path_2_5
  · exact False.elim (he (by decide))
  · exact False.elim (he (by decide))
  · exact h21_path_3_1
  · exact h21_path_3_2
  · exact h21_path_3_3
  · exact h21_path_3_4
  · exact False.elim (he (by decide))
  · exact False.elim (he (by decide))
  · exact False.elim (he (by decide))
  · exact False.elim (he (by decide))
  · exact h21_path_4_2
  · exact h21_path_4_3
  · exact h21_path_4_4
  · exact h21_path_4_5
  · exact False.elim (he (by decide))
  · exact h21_path_5_0
  · exact h21_path_5_1
  · exact h21_path_5_2
  · exact h21_path_5_3
  · exact h21_path_5_4
  · exact False.elim (he (by decide))
  · exact h21_path_5_6
  · exact False.elim (he (by decide))
  · exact False.elim (he (by decide))
  · exact h21_path_6_2
  · exact False.elim (he (by decide))
  · exact False.elim (he (by decide))
  · exact False.elim (he (by decide))
  · exact False.elim (he (by decide))

end C10