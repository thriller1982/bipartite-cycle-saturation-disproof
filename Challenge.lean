module

public import Init

@[expose] public section

/-!
# Counterexamples to bipartite C₈ and C₁₀ saturation equalities

The two parts of the host are disjoint, even when vertices share the same
numeric label. The edge list describes a spanning subgraph of the complete
bipartite host. Saturation means it contains no ordinary simple cycle of
the specified length, and adding any missing cross edge creates one.

For parts of size at least 6, the eight-cycle construction has n+m+3
edges, strictly fewer than the conjectured n+m+5. For parts of size at
least 7, the ten-cycle construction has n+m+7 edges, strictly fewer than
the conjectured n+m+11.
-/

namespace C8

abbrev Edges := List (Nat × Nat)

def E (g : Edges) (a b : Nat) : Prop := (a,b) ∈ g

def Bounded (g : Edges) (n m : Nat) : Prop :=
  ∀ a b, E g a b → a<n ∧ b<m

def next (i : Fin 4) : Fin 4 := ⟨(i.val+1)%4, Nat.mod_lt _ (Nat.succ_pos 3)⟩

def Distinct (u : Fin 4 → Nat) : Prop := ∀ i j, u i = u j → i=j

def Cycle (g : Edges) : Prop :=
  ∃ u v : Fin 4 → Nat, Distinct u ∧ Distinct v ∧
    (∀ i, E g (u i) (v i)) ∧ (∀ i, E g (u (next i)) (v i))

def Free (g : Edges) : Prop := ¬ Cycle g

def Saturated (g : Edges) (n m : Nat) : Prop :=
  Free g ∧ ∀ a b, a<n → b<m → ¬ E g a b → Cycle (g ++ [(a,b)])

theorem c8_saturation_disproof (n m : Nat) (hn : 6 ≤ n) (hm : 6 ≤ m) :
    ∃ g : Edges, Bounded g n m ∧ g.Nodup ∧ Saturated g n m ∧
      g.length = n + m + 3 ∧ g.length < n + m + 5 := by
  sorry

end C8

namespace C10

abbrev Edges := List (Nat × Nat)

def E (g : Edges) (a b : Nat) : Prop := (a,b) ∈ g

def Bounded (g : Edges) (n m : Nat) : Prop :=
  ∀ a b, E g a b → a<n ∧ b<m

def next (i : Fin 5) : Fin 5 := ⟨(i.val+1)%5, Nat.mod_lt _ (Nat.succ_pos 4)⟩

def Distinct (u : Fin 5 → Nat) : Prop := ∀ i j, u i = u j → i=j

def Cycle (g : Edges) : Prop :=
  ∃ u v : Fin 5 → Nat, Distinct u ∧ Distinct v ∧
    (∀ i, E g (u i) (v i)) ∧ (∀ i, E g (u (next i)) (v i))

def Free (g : Edges) : Prop := ¬ Cycle g

def Saturated (g : Edges) (n m : Nat) : Prop :=
  Free g ∧ ∀ a b, a<n → b<m → ¬ E g a b → Cycle (g ++ [(a,b)])

theorem c10_saturation_disproof (n m : Nat) (hn : 7 ≤ n) (hm : 7 ≤ m) :
    ∃ g : Edges, Bounded g n m ∧ g.Nodup ∧ Saturated g n m ∧
      g.length = n + m + 7 ∧ g.length < n + m + 11 := by
  sorry

end C10
