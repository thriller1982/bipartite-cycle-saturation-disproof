module

public import C10.Seed
public import C10.Core
public import C10.Leaf

@[expose] public section

namespace C10

structure FamilyAt (g : Edges) (n m : Nat) : Prop where
  bounded : Bounded g n m
  nodup : g.Nodup
  free : Free g
  paths : Witnesses g n m
  leftLeaf : LeftLeaf g 5 5
  rightLeaf : RightLeaf g 2 1
  count : g.length = n + m + 7

theorem family_seed : FamilyAt H21 7 7 :=
  ⟨h21_bounds, h21_nodup, h21_free, h21_witnesses,
    ⟨(h21_left_leaf 5).mpr rfl, fun b => (h21_left_leaf b).mp⟩,
    ⟨(h21_right_leaf 1).mpr rfl, fun a => (h21_right_leaf a).mp⟩,
    by simpa using h21_length⟩

theorem family_left {g : Edges} {n m : Nat} (hn : 7 ≤ n)
    (h : FamilyAt g n m) : FamilyAt (extendL g n 5) (n+1) m := by
  obtain ⟨bd, nd, fr, wit⟩ := extendL_valid h.bounded h.nodup h.free h.paths h.leftLeaf
  refine ⟨bd,nd,fr,wit,extendL_leftLeaf (by omega) h.leftLeaf,
    extendL_rightLeaf (by decide) h.rightLeaf,?_⟩
  simp [extendL,h.count]
  omega

theorem family_right {g : Edges} {n m : Nat} (hm : 7 ≤ m)
    (h : FamilyAt g n m) : FamilyAt (extendR g m 1) n (m+1) := by
  obtain ⟨bd, nd, fr, wit⟩ := extendR_valid h.bounded h.nodup h.free h.paths h.rightLeaf
  refine ⟨bd,nd,fr,wit,extendR_leftLeaf (by decide) h.leftLeaf,
    extendR_rightLeaf (by omega) h.rightLeaf,?_⟩
  simp [extendR,h.count]
  omega

def leftFamily : Nat → Edges
  | 0 => H21
  | p+1 => extendL (leftFamily p) (7+p) 5

def family (p : Nat) : Nat → Edges
  | 0 => leftFamily p
  | q+1 => extendR (family p q) (7+q) 1

theorem leftFamily_spec (p : Nat) : FamilyAt (leftFamily p) (7+p) 7 := by
  induction p with
  | zero => exact family_seed
  | succ p ih => exact family_left (by omega) ih

theorem family_spec (p q : Nat) : FamilyAt (family p q) (7+p) (7+q) := by
  induction q with
  | zero => exact leftFamily_spec p
  | succ q ih => exact family_right (by omega) ih

/-- All host points are retained; each possible added edge is a cross pair.
The conjectured constant at cycle length ten is eleven, not seven. -/
theorem c10_saturation_disproof (n m : Nat) (hn : 7 ≤ n) (hm : 7 ≤ m) :
    ∃ g : Edges, Bounded g n m ∧ g.Nodup ∧ Saturated g n m ∧
      g.length = n + m + 7 ∧ g.length < n + m + 11 := by
  let p := n-7
  let q := m-7
  have ep : 7+p = n := by dsimp [p]; omega
  have eq : 7+q = m := by dsimp [q]; omega
  have h := family_spec p q
  rw [ep,eq] at h
  exact ⟨family p q, h.bounded, h.nodup,
    saturated_of_witnesses h.free h.paths, h.count, by rw [h.count]; omega⟩

end C10
