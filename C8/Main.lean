module

public import C8.Seed
public import C8.Core
public import C8.Leaf

@[expose] public section

namespace C8

structure FamilyAt (g : Edges) (n m : Nat) : Prop where
  bounded : Bounded g n m
  nodup : g.Nodup
  free : Free g
  paths : Witnesses g n m
  leftLeaf : LeftLeaf g 5 4
  rightLeaf : RightLeaf g 5 4
  count : g.length = n + m + 3

theorem h15_leftLeaf : LeftLeaf H15 5 4 := by
  constructor
  · decide
  · intro z h
    simpa [E, H15] using h

theorem h15_rightLeaf : RightLeaf H15 5 4 := by
  constructor
  · decide
  · intro z h
    simpa [E, H15] using h

theorem family_seed : FamilyAt H15 6 6 :=
  ⟨h15_bounds, h15_nodup, h15_free, h15_witnesses, h15_leftLeaf, h15_rightLeaf,
    by simpa using h15_length⟩

theorem family_left {g : Edges} {n m : Nat} (hn : 6 ≤ n)
    (h : FamilyAt g n m) : FamilyAt (extendL g n 4) (n+1) m := by
  obtain ⟨bd, nd, fr, wit⟩ := extendL_valid h.bounded h.nodup h.free h.paths h.leftLeaf
  refine ⟨bd,nd,fr,wit,extendL_leftLeaf (by omega) h.leftLeaf,
    extendL_rightLeaf (by decide) h.rightLeaf,?_⟩
  simp [extendL,h.count]
  omega

theorem family_right {g : Edges} {n m : Nat} (hm : 6 ≤ m)
    (h : FamilyAt g n m) : FamilyAt (extendR g m 4) n (m+1) := by
  obtain ⟨bd, nd, fr, wit⟩ := extendR_valid h.bounded h.nodup h.free h.paths h.rightLeaf
  refine ⟨bd,nd,fr,wit,extendR_leftLeaf (by decide) h.leftLeaf,
    extendR_rightLeaf (by omega) h.rightLeaf,?_⟩
  simp [extendR,h.count]
  omega

def leftFamily : Nat → Edges
  | 0 => H15
  | p+1 => extendL (leftFamily p) (6+p) 4

def family (p : Nat) : Nat → Edges
  | 0 => leftFamily p
  | q+1 => extendR (family p q) (6+q) 4

theorem leftFamily_spec (p : Nat) : FamilyAt (leftFamily p) (6+p) 6 := by
  induction p with
  | zero => exact family_seed
  | succ p ih => exact family_left (by omega) ih

theorem family_spec (p q : Nat) : FamilyAt (family p q) (6+p) (6+q) := by
  induction q with
  | zero => exact leftFamily_spec p
  | succ q ih => exact family_right (by omega) ih

/-- An explicit spanning subgraph of the named complete bipartite host.
Bounds certify host membership, and nonedges range over every host pair. -/
theorem c8_saturation_disproof (n m : Nat) (hn : 6 ≤ n) (hm : 6 ≤ m) :
    ∃ g : Edges, Bounded g n m ∧ g.Nodup ∧ Saturated g n m ∧
      g.length = n + m + 3 ∧ g.length < n + m + 5 := by
  let p := n-6
  let q := m-6
  have ep : 6+p = n := by dsimp [p]; omega
  have eq : 6+q = m := by dsimp [q]; omega
  have h := family_spec p q
  rw [ep,eq] at h
  exact ⟨family p q, h.bounded, h.nodup,
    saturated_of_witnesses h.free h.paths, h.count, by rw [h.count]; omega⟩

end C8
