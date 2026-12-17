import Target
import GraphicalZonotope.ForestCount

open Set
open scoped BigOperators

namespace GraphicalZonotope

private noncomputable def startMass {n m : ℕ} (g : Fin m → Fin n × Fin n) (t : ℕ)
    (a : Fin n) : ℤ :=
  ∑ i, if (g i).1 ≠ (g i).2 ∧ a = (g i).1 then (t : ℤ) else 0

private theorem edge_contribution {n m : ℕ} (g : Fin m → Fin n × Fin n) (t : ℕ)
    (i : Fin m) (a : Fin n) (w : ℝ) :
    (if (g i).1 = (g i).2 then 0 else
      (if a = (g i).1 then (t : ℝ) - w else 0) +
      (if a = (g i).2 then w else 0)) =
      (if (g i).1 ≠ (g i).2 ∧ a = (g i).1 then (t : ℝ) else 0) +
      w * edgeVector (g i).1 (g i).2 a := by
  by_cases he : (g i).1 = (g i).2
  · simp [he, edgeVector]
  · by_cases h₁ : a = (g i).1 <;> by_cases h₂ : a = (g i).2 <;>
      simp [he, Ne.symm he, h₁, h₂, edgeVector, vertexVector, Pi.sub_apply] <;> ring

private theorem coordinates_eq_translate {n m : ℕ} (g : Fin m → Fin n × Fin n) (t : ℕ)
    (w : Fin m → ℝ) (a : Fin n) :
    (∑ i : Fin m, (if (g i).1 = (g i).2 then 0 else
      (if a = (g i).1 then (t : ℝ) - w i else 0) +
      (if a = (g i).2 then w i else 0))) =
      (startMass g t a : ℝ) + ∑ i : Fin m, w i * edgeVector (g i).1 (g i).2 a := by
  simp_rw [edge_contribution]
  rw [Finset.sum_add_distrib]
  simp [startMass, Int.cast_sum, apply_ite ((↑) : ℤ → ℝ)]

/-- Translating by the integral initial-vertex contribution preserves all lattice counts. -/
theorem latticeCount_eq_centered {n m : ℕ} (g : Fin m → Fin n × Fin n) (t : ℕ) :
    jzLatticeCount g t = centeredCount g Finset.univ t := by
  unfold jzLatticeCount centeredCount
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.subRight (startMass g t)) ?_
  intro x
  rw [mem_centeredZonotope]
  change (∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ (t : ℝ)) ∧
     ∀ a, (x a : ℝ) = _) ↔
    ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ (t : ℝ)) ∧
      ∀ a, (((x - startMass g t) a : ℤ) : ℝ) =
        ∑ i : Fin m, w i * edgeVector (g i).1 (g i).2 a
  apply exists_congr
  intro w
  refine and_congr_right fun _ => forall_congr' fun a => ?_
  rw [coordinates_eq_translate, Pi.sub_apply, Int.cast_sub]
  constructor <;> intro h <;> linarith

theorem exact_lattice_formula (n m : ℕ) (g : Fin m → Fin n × Fin n) (t : ℕ) :
    (jzLatticeCount g t : ℤ) =
      ∑ B ∈ ((Finset.univ : Finset (Fin m)).powerset.filter
        (fun B => jzRank g B = B.card)), (t : ℤ) ^ B.card := by
  rw [latticeCount_eq_centered, centeredCount_eq_filter_sum, Nat.cast_sum]
  have hr (B : Finset (Fin m)) : rank g B = jzRank g B := by
    have hC : connectivity g B = jzConnectivity g B := rfl
    rw [rank, jzRank, hC]
    simp
  simp_rw [hr, Nat.cast_pow]

end GraphicalZonotope
