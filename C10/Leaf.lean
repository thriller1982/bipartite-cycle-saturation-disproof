module

public import C10.Model

@[expose] public section

namespace C10

def extendL (g : Edges) (n b : Nat) : Edges := g ++ [(n,b)]
def extendR (g : Edges) (m a : Nat) : Edges := g ++ [(a,m)]

theorem extendL_length (g : Edges) (n b : Nat) :
    (extendL g n b).length = g.length + 1 := by simp [extendL]

theorem extendR_length (g : Edges) (m a : Nat) :
    (extendR g m a).length = g.length + 1 := by simp [extendR]

theorem extendL_edge {g : Edges} {n b x y : Nat} :
    E (extendL g n b) x y ↔ E g x y ∨ (x=n ∧ y=b) := by
  simp [E, extendL]

theorem extendR_edge {g : Edges} {m a x y : Nat} :
    E (extendR g m a) x y ↔ E g x y ∨ (x=a ∧ y=m) := by
  simp [E, extendR]

private theorem append_singleton_distinct {g : Edges} (nd : g.Nodup)
    {p : Nat × Nat} (hp : p ∉ g) : (g ++ [p]).Nodup := by
  change (g ++ [p]).Pairwise (fun a b => a ≠ b)
  rw [List.pairwise_append]
  refine ⟨nd, by simp, ?_⟩
  intro a ha b hb heq
  have be : b = p := by simpa using hb
  exact hp ((heq.trans be) ▸ ha)

private theorem next_of_ne_four {i : Fin 5} (hi : i ≠ 4) : next i ≠ 0 := by
  rcases fin5_cases i with h | h | h | h | h
  · subst i; decide
  · subst i; decide
  · subst i; decide
  · subst i; decide
  · exact (hi h).elim

private theorem next_different (i : Fin 5) : next i ≠ i := by
  rcases fin5_cases i with h | h | h | h | h <;> subst i <;> decide

private theorem next_at_prev (i : Fin 5) : next (prev i) = i := by
  rcases fin5_cases i with h | h | h | h | h <;> subst i <;> decide

private theorem prev_different (i : Fin 5) : prev i ≠ i := by
  rcases fin5_cases i with h | h | h | h | h <;> subst i <;> decide

private theorem path_lift {g h : Edges} {a b : Nat}
    (lift : ∀ x y, E g x y → E h x y) : Path g a b → Path h a b := by
  rintro ⟨u,v,ua,vb,du,dv,eu,ev⟩
  exact ⟨u,v,ua,vb,du,dv,(fun i => lift _ _ (eu i)),(fun i hi => lift _ _ (ev i hi))⟩

private theorem replace_distinct {u : Fin 5 → Nat} (du : Distinct u) (k : Fin 5) (q : Nat)
    (fresh : ∀ i, u i ≠ q) :
    Distinct (fun i => if i = k then q else u i) := by
  intro i j h
  by_cases ik : i = k <;> by_cases jk : j = k
  · exact ik.trans jk.symm
  · simp [ik,jk] at h
    exact (fresh j h.symm).elim
  · simp [ik,jk] at h
    exact (fresh i h).elim
  · simp [ik,jk] at h
    exact du i j h

theorem extendL_leftLeaf {g : Edges} {n a b k : Nat} (an : a<n)
    (leaf : LeftLeaf g a b) : LeftLeaf (extendL g n k) a b := by
  refine ⟨extendL_edge.mpr (Or.inl leaf.1), ?_⟩
  intro z hz
  rcases extendL_edge.mp hz with h | ⟨h,_⟩
  · exact leaf.2 z h
  · omega

theorem extendL_rightLeaf {g : Edges} {n a b k : Nat} (bk : b≠k)
    (leaf : RightLeaf g b a) : RightLeaf (extendL g n k) b a := by
  refine ⟨extendL_edge.mpr (Or.inl leaf.1), ?_⟩
  intro z hz
  rcases extendL_edge.mp hz with h | ⟨_,h⟩
  · exact leaf.2 z h
  · exact (bk h).elim

theorem extendR_rightLeaf {g : Edges} {m a b k : Nat} (bm : b<m)
    (leaf : RightLeaf g b a) : RightLeaf (extendR g m k) b a := by
  refine ⟨extendR_edge.mpr (Or.inl leaf.1), ?_⟩
  intro z hz
  rcases extendR_edge.mp hz with h | ⟨_,h⟩
  · exact leaf.2 z h
  · omega

theorem extendR_leftLeaf {g : Edges} {m a b k : Nat} (ak : a≠k)
    (leaf : LeftLeaf g a b) : LeftLeaf (extendR g m k) a b := by
  refine ⟨extendR_edge.mpr (Or.inl leaf.1), ?_⟩
  intro z hz
  rcases extendR_edge.mp hz with h | ⟨h,_⟩
  · exact leaf.2 z h
  · exact (ak h).elim

private theorem extendL_free {g : Edges} {n m b : Nat}
    (bound : Bounded g n m) (free : Free g) : Free (extendL g n b) := by
  rintro ⟨u,v,du,dv,eu,ev⟩
  have freshLeaf : ∀ x y, u x = n → E (extendL g n b) (u x) y → y = b := by
    intro x y heq hx
    rcases extendL_edge.mp hx with before | ⟨_,h⟩
    · have hlt := (bound _ _ before).1
      omega
    · exact h
  have un : ∀ i, u i ≠ n := by
    intro i hi
    have e₁ : v i = b := freshLeaf i _ hi (eu i)
    have h := ev (prev i)
    rw [next_at_prev] at h
    have e₂ : v (prev i) = b := freshLeaf i _ hi h
    exact prev_different i (dv _ _ (e₂.trans e₁.symm))
  apply free
  refine ⟨u,v,du,dv,?_,?_⟩
  · intro i
    exact (extendL_edge.mp (eu i)).resolve_right (fun h => un i h.1)
  · intro i
    exact (extendL_edge.mp (ev i)).resolve_right (fun h => un (next i) h.1)

private theorem extendR_free {g : Edges} {n m a : Nat}
    (bound : Bounded g n m) (free : Free g) : Free (extendR g m a) := by
  rintro ⟨u,v,du,dv,eu,ev⟩
  have freshLeaf : ∀ x y, v y = m → E (extendR g m a) x (v y) → x = a := by
    intro x y heq hx
    rcases extendR_edge.mp hx with before | ⟨h,_⟩
    · have hlt := (bound _ _ before).2
      omega
    · exact h
  have vm : ∀ i, v i ≠ m := by
    intro i hi
    have e₁ : u i = a := freshLeaf _ i hi (eu i)
    have e₂ : u (next i) = a := freshLeaf _ i hi (ev i)
    exact next_different i (du _ _ (e₂.trans e₁.symm))
  apply free
  refine ⟨u,v,du,dv,?_,?_⟩
  · intro i
    exact (extendR_edge.mp (eu i)).resolve_right (fun h => vm i h.2)
  · intro i
    exact (extendR_edge.mp (ev i)).resolve_right (fun h => vm i h.2)

private theorem extendL_witnesses {g : Edges} {n m a b : Nat} (bound : Bounded g n m)
    (wit : Witnesses g n m) (leaf : LeftLeaf g a b) : Witnesses (extendL g n b) (n+1) m := by
  intro x y hx hy missing
  by_cases old : x<n
  · exact path_lift (fun _ _ h => extendL_edge.mpr (Or.inl h))
      (wit x y old hy (fun h => missing (extendL_edge.mpr (Or.inl h))))
  have xn : x = n := by omega
  subst x
  have ynb : y ≠ b := fun hyb => missing (extendL_edge.mpr (Or.inr ⟨rfl,hyb⟩))
  obtain ⟨u,v,ua,vb,du,dv,eu,ev⟩ := wit a y (bound _ _ leaf.1).1 hy
    (fun h => ynb (leaf.2 y h))
  have fv : v 0 = b := leaf.2 _ (by simpa only [ua] using eu 0)
  have fresh : ∀ i, u i ≠ n := fun i => Nat.ne_of_lt (bound _ _ (eu i)).1
  let u' : Fin 5 → Nat := fun i => if i = 0 then n else u i
  refine ⟨u',v,by simp [u'],vb,replace_distinct du 0 n fresh,dv,?_,?_⟩
  · intro i
    by_cases h : i = 0
    · subst i
      simpa only [u',ite_eq_left rfl,fv] using
        (extendL_edge.mpr (Or.inr ⟨rfl,rfl⟩) : E (extendL g n b) n b)
    · simpa only [u',ite_eq_right h] using extendL_edge.mpr (Or.inl (eu i))
  · intro i hi
    simpa only [u',ite_eq_right (next_of_ne_four hi)] using extendL_edge.mpr (Or.inl (ev i hi))

private theorem extendR_witnesses {g : Edges} {n m a b : Nat} (bound : Bounded g n m)
    (wit : Witnesses g n m) (leaf : RightLeaf g b a) : Witnesses (extendR g m a) n (m+1) := by
  intro x y hx hy missing
  by_cases old : y<m
  · exact path_lift (fun _ _ h => extendR_edge.mpr (Or.inl h))
      (wit x y hx old (fun h => missing (extendR_edge.mpr (Or.inl h))))
  have ym : y = m := by omega
  subst y
  have xna : x ≠ a := fun hxa => missing (extendR_edge.mpr (Or.inr ⟨hxa,rfl⟩))
  obtain ⟨u,v,ua,vb,du,dv,eu,ev⟩ := wit x b hx (bound _ _ leaf.1).2
    (fun h => xna (leaf.2 x h))
  have fu : u 4 = a := leaf.2 _ (by simpa only [vb] using eu 4)
  have fresh : ∀ i, v i ≠ m := fun i => Nat.ne_of_lt (bound _ _ (eu i)).2
  let v' : Fin 5 → Nat := fun i => if i = 4 then m else v i
  refine ⟨u,v',ua,by simp [v'],du,replace_distinct dv 4 m fresh,?_,?_⟩
  · intro i
    by_cases h : i = 4
    · subst i
      simpa only [v',ite_eq_left rfl,fu] using
        (extendR_edge.mpr (Or.inr ⟨rfl,rfl⟩) : E (extendR g m a) a m)
    · simpa only [v',ite_eq_right h] using extendR_edge.mpr (Or.inl (eu i))
  · intro i hi
    simpa only [v',ite_eq_right hi] using extendR_edge.mpr (Or.inl (ev i hi))

/-- Add one new left vertex as a copy of an existing left leaf. -/
theorem extendL_valid {g : Edges} {n m a b : Nat} (bound : Bounded g n m)
    (nd : g.Nodup) (free : Free g) (wit : Witnesses g n m) (leaf : LeftLeaf g a b) :
    Bounded (extendL g n b) (n+1) m ∧ (extendL g n b).Nodup ∧
    Free (extendL g n b) ∧ Witnesses (extendL g n b) (n+1) m := by
  refine ⟨?_,?_,extendL_free bound free,extendL_witnesses bound wit leaf⟩
  · intro x y h
    rcases extendL_edge.mp h with old | ⟨rfl,rfl⟩
    · have h := bound _ _ old
      exact ⟨by omega,h.2⟩
    · exact ⟨by omega,(bound _ _ leaf.1).2⟩
  · apply append_singleton_distinct nd
    intro h
    have hlt := (bound n b h).1
    omega

/-- Add one new right vertex as a copy of an existing right leaf. -/
theorem extendR_valid {g : Edges} {n m a b : Nat} (bound : Bounded g n m)
    (nd : g.Nodup) (free : Free g) (wit : Witnesses g n m) (leaf : RightLeaf g b a) :
    Bounded (extendR g m a) n (m+1) ∧ (extendR g m a).Nodup ∧
    Free (extendR g m a) ∧ Witnesses (extendR g m a) n (m+1) := by
  refine ⟨?_,?_,extendR_free bound free,extendR_witnesses bound wit leaf⟩
  · intro x y h
    rcases extendR_edge.mp h with old | ⟨rfl,rfl⟩
    · have h := bound _ _ old
      exact ⟨h.1,by omega⟩
    · exact ⟨(bound _ _ leaf.1).1,by omega⟩
  · apply append_singleton_distinct nd
    intro h
    have hlt := (bound a m h).2
    omega

end C10
