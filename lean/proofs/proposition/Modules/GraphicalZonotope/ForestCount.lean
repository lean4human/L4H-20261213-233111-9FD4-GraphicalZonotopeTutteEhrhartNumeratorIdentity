import GraphicalZonotope.GraphConnectivity

namespace GraphicalZonotope

universe u
variable {E : Type*} [DecidableEq E]

theorem rank_le_card (A : Finset E) :
    ∀ {V : Type u} [DecidableEq V] [Finite V] (g : E → V × V), rank g A ≤ A.card := by
  induction A using Finset.induction_on with
  | empty =>
    intro V _ _ g
    simp
  | @insert i A hi ih =>
    intro V _ _ g
    rw [Finset.card_insert_of_notMem hi]
    by_cases h : (g i).1 = (g i).2
    · have he : rank g (insert i A) = rank g A := by
        unfold rank
        rw [connectivity_insert_loop g A h]
      exact he ▸ Nat.le_succ_of_le (ih g)
    · rw [rank_insert_nonloop g A h]
      exact Nat.succ_le_succ (ih (contractedEdges g h))

private theorem sum_powerset_split {M : Type*} [AddCommMonoid M] {i : E} {A : Finset E}
    (hi : i ∉ A) (f : Finset E → M) :
    (∑ B ∈ (insert i A).powerset, f B) =
      (∑ B ∈ A.powerset, f B) + (∑ B ∈ A.powerset, f (insert i B)) := by
  rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
  · intro X hX Y hY hXY
    have hx : i ∉ X := fun h => hi (Finset.mem_powerset.mp hX h)
    have hy : i ∉ Y := fun h => hi (Finset.mem_powerset.mp hY h)
    simpa only [Finset.erase_insert hx, Finset.erase_insert hy] using
      congrArg (fun s : Finset E => s.erase i) hXY
  · refine Finset.disjoint_left.mpr fun X hX hY => ?_
    obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp hY
    exact hi (Finset.mem_powerset.mp hX (Finset.mem_insert_self i Y))

private noncomputable def forestWeight {V : Type*} (g : E → V × V)
    (t : ℕ) (B : Finset E) : ℕ :=
  if rank g B = B.card then t ^ B.card else 0

/-- The centered lattice count is the generating function of the independent edge sets. -/
theorem centeredCount_eq_sum (A : Finset E) (t : ℕ) :
    ∀ {V : Type u} [DecidableEq V] [Finite V] (g : E → V × V),
      centeredCount g A t = ∑ B ∈ A.powerset, forestWeight g t B := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro V _ _ g
    simp [forestWeight]
  | @insert i A hi ih =>
    intro V _ _ g
    rw [sum_powerset_split hi]
    by_cases h : (g i).1 = (g i).2
    · rw [centeredCount_insert_loop g A hi h, ih g]
      have hz : (∑ B ∈ A.powerset, forestWeight g t (insert i B)) = 0 := by
        apply Finset.sum_eq_zero
        intro B hB
        have hn : i ∉ B := fun hm => hi (Finset.mem_powerset.mp hB hm)
        have hlt : rank g (insert i B) < (insert i B).card := by
          rw [Finset.card_insert_of_notMem hn]
          unfold rank at *
          rw [connectivity_insert_loop g B h]
          exact Nat.lt_succ_of_le (rank_le_card B g)
        simp [forestWeight, hlt.ne]
      rw [hz, add_zero]
    · rw [centeredCount_insert_nonloop g A hi h t, ih g,
        ih (contractedEdges g h), Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro B hB
      have hn : i ∉ B := fun hm => hi (Finset.mem_powerset.mp hB hm)
      simp [forestWeight, rank_insert_nonloop g B h, Finset.card_insert_of_notMem hn,
        pow_succ, ite_mul]

theorem centeredCount_eq_filter_sum {V : Type u} [DecidableEq V] [Finite V]
    (g : E → V × V) (A : Finset E) (t : ℕ) :
    centeredCount g A t =
      ∑ B ∈ A.powerset.filter (fun B => rank g B = B.card), t ^ B.card := by
  classical
  rw [centeredCount_eq_sum A t g, Finset.sum_filter]
  rfl

end GraphicalZonotope
