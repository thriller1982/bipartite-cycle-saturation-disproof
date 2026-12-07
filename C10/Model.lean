module

public import Init

@[expose] public section

namespace C10

abbrev Edges := List (Nat × Nat)

def E (g : Edges) (a b : Nat) : Prop := (a,b) ∈ g

instance (g : Edges) (a b : Nat) : Decidable (E g a b) := inferInstanceAs (Decidable ((a,b) ∈ g))

def Bounded (g : Edges) (n m : Nat) : Prop :=
  ∀ a b, E g a b → a<n ∧ b<m

def next (i : Fin 5) : Fin 5 := ⟨(i.val+1)%5, Nat.mod_lt _ (Nat.succ_pos 4)⟩
def prev (i : Fin 5) : Fin 5 := ⟨(i.val+4)%5, by omega⟩

theorem fin5_cases (i : Fin 5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by
  obtain ⟨v,hv⟩ := i
  have hh : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases hh with h|h|h|h|h <;> subst v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem prev_next (i : Fin 5) : prev (next i) = i := by
  rcases fin5_cases i with h|h|h|h|h <;> subst i <;> decide

theorem next_prev (i : Fin 5) : next (prev i) = i := by
  rcases fin5_cases i with h|h|h|h|h <;> subst i <;> decide

theorem next_ne_self (i : Fin 5) : next i ≠ i := by
  rcases fin5_cases i with h|h|h|h|h <;> subst i <;> decide

theorem prev_ne_self (i : Fin 5) : prev i ≠ i := by
  rcases fin5_cases i with h|h|h|h|h <;> subst i <;> decide

def Distinct (u : Fin 5 → Nat) : Prop := ∀ i j, u i = u j → i=j

/-- A simple non-induced alternating ten-cycle. Left and right vertices
are in different parts, even if they happen to have identical Nat labels. -/
def Cycle (g : Edges) : Prop :=
  ∃ u v : Fin 5 → Nat, Distinct u ∧ Distinct v ∧
    (∀ i, E g (u i) (v i)) ∧ (∀ i, E g (u (next i)) (v i))

def Free (g : Edges) : Prop := ¬ Cycle g

/-- Nine old edges on ten different vertices, from left a to right b. -/
def Path (g : Edges) (a b : Nat) : Prop :=
  ∃ u v : Fin 5 → Nat, u 0=a ∧ v 4=b ∧ Distinct u ∧ Distinct v ∧
    (∀ i, E g (u i) (v i)) ∧ (∀ i, i ≠ 4 → E g (u (next i)) (v i))

def Witnesses (g : Edges) (n m : Nat) : Prop :=
  ∀ a b, a<n → b<m → ¬ E g a b → Path g a b

def LeftLeaf (g : Edges) (a b : Nat) : Prop :=
  E g a b ∧ ∀ z, E g a z → z=b

def RightLeaf (g : Edges) (b a : Nat) : Prop :=
  E g a b ∧ ∀ z, E g z b → z=a

/-- Original saturation definition. The host consists of all cross pairs. -/
def Saturated (g : Edges) (n m : Nat) : Prop :=
  Free g ∧ ∀ a b, a<n → b<m → ¬ E g a b → Cycle (g ++ [(a,b)])

theorem cycle_after_add_of_path {g : Edges} {a b : Nat} (h : Path g a b) :
    Cycle (g ++ [(a,b)]) := by
  obtain ⟨u,v,ua,vb,ud,vd,p,q⟩ := h
  refine ⟨u,v,ud,vd,?_,?_⟩
  · intro i
    exact List.mem_append.mpr (Or.inl (p i))
  · intro i
    by_cases hi : i = 4
    · subst i
      have hh : next (4 : Fin 5) = 0 := by decide
      rw [hh,ua,vb]
      exact List.mem_append.mpr (Or.inr (by simp))
    · exact List.mem_append.mpr (Or.inl (q i hi))

theorem saturated_of_witnesses {g : Edges} {n m : Nat}
    (free : Free g) (w : Witnesses g n m) : Saturated g n m :=
  ⟨free, fun a b ha hb h => cycle_after_add_of_path (w a b ha hb h)⟩

end C10
