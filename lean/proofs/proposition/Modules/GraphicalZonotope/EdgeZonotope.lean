import GraphicalZonotope.ContractCoordinates

open Set
open scoped Pointwise

namespace GraphicalZonotope

section Zonotope

variable {E V : Type*} [DecidableEq V]

private def weightsBox (t : ℕ) : Set (E → ℝ) :=
  Set.univ.pi fun _ => Icc 0 (t : ℝ)

private noncomputable def centeredSum (g : E → V × V) (A : Finset E) :
    (E → ℝ) →L[ℝ] (V → ℝ) :=
  ContinuousLinearMap.pi fun a => ∑ i ∈ A,
    (edgeVector (g i).1 (g i).2 a : ℝ) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ) i

@[simp] private theorem centeredSum_apply (g : E → V × V) (A : Finset E) (w : E → ℝ) :
    centeredSum g A w = ∑ i ∈ A, w i • edgeVector (g i).1 (g i).2 := by
  ext a
  simp [centeredSum, Finset.sum_apply, mul_comm]

/-- The Minkowski sum of the centered edge segments indexed by A. -/
noncomputable def centeredZonotope (g : E → V × V) (A : Finset E) (t : ℕ) :
    Set (V → ℝ) := centeredSum g A '' weightsBox t

theorem centeredZonotope_isCompact (g : E → V × V) (A : Finset E) (t : ℕ) :
    IsCompact (centeredZonotope g A t) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).image (centeredSum g A).continuous

theorem centeredZonotope_convex (g : E → V × V) (A : Finset E) (t : ℕ) :
    Convex ℝ (centeredZonotope g A t) :=
  (convex_pi fun _ _ => convex_Icc _ _).linear_image (centeredSum g A).toLinearMap

@[simp] private theorem mem_weightsBox {t : ℕ} {w : E → ℝ} :
    w ∈ weightsBox t ↔ ∀ i, w i ∈ Icc 0 (t : ℝ) := by
  unfold weightsBox
  exact ⟨fun hw i => Set.mem_pi.mp hw i (Set.mem_univ _),
    fun hw => Set.mem_pi.mpr fun i _ => hw i⟩

theorem mem_centeredZonotope (g : E → V × V) (A : Finset E) (t : ℕ) (x : V → ℝ) :
    x ∈ centeredZonotope g A t ↔
      ∃ w : E → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ (t : ℝ)) ∧
        ∀ a, x a = ∑ i ∈ A, w i * edgeVector (g i).1 (g i).2 a := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, mem_weightsBox.mp hw, fun a => by simp [Finset.sum_apply]⟩
  · rintro ⟨w, hw, hx⟩
    refine ⟨w, mem_weightsBox.mpr hw, ?_⟩
    funext a
    simpa [Finset.sum_apply] using (hx a).symm

theorem centeredZonotope_insert [DecidableEq E] (g : E → V × V) (A : Finset E) {i : E}
    (hi : i ∉ A) (t : ℕ) :
    centeredZonotope g (insert i A) t =
      centeredZonotope g A t +
        (fun r : ℝ => r • edgeVector (g i).1 (g i).2) '' Icc 0 t := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine Set.mem_add.mpr ⟨centeredSum g A w, ⟨w, hw, rfl⟩,
      w i • edgeVector (g i).1 (g i).2, ⟨w i, mem_weightsBox.mp hw i, rfl⟩, ?_⟩
    simp [Finset.sum_insert hi, add_comm]
  · intro hx
    obtain ⟨_, ⟨w, hw, rfl⟩, _, ⟨r, hr, rfl⟩, rfl⟩ := Set.mem_add.mp hx
    refine ⟨Function.update w i r, mem_weightsBox.mpr ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        simpa using hr
      · simpa [Function.update_of_ne hj] using mem_weightsBox.mp hw j
    · simp only [centeredSum_apply, Finset.sum_insert hi, Function.update_self]
      rw [add_comm (∑ j ∈ A, w j • edgeVector (g j).1 (g j).2)]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        rw [Function.update_of_ne hji]

@[simp] theorem centeredZonotope_empty (g : E → V × V) (t : ℕ) :
    centeredZonotope g ∅ t = {0} := by
  ext x
  constructor
  · rintro ⟨w, _, rfl⟩
    simp
  · rintro (rfl : x = 0)
    exact ⟨0, mem_weightsBox.mpr fun _ => ⟨le_rfl, Nat.cast_nonneg _⟩, by simp⟩

def contractedEdges (g : E → V × V) {u v : V} (h : v ≠ u) :
    E → Other u × Other u :=
  fun i => (contraction h (g i).1, contraction h (g i).2)

theorem project_centeredZonotope (g : E → V × V) (A : Finset E) (t : ℕ) {u v : V}
    (h : v ≠ u) :
    Prod.fst '' (splitLinear h '' centeredZonotope g A t) =
      centeredZonotope (contractedEdges g h) A t := by
  have heq (w : E → ℝ) :
      (splitLinear h (centeredSum g A w)).1 = centeredSum (contractedEdges g h) A w := by
    simp only [centeredSum_apply, map_sum, map_smul, Prod.fst_sum]
    exact Finset.sum_congr rfl fun i _ => by
      change w i • (splitLinear h (edgeVector (g i).1 (g i).2)).1 = _
      rw [split_edge_project]
      rfl
  rw [centeredZonotope, centeredZonotope, Set.image_image, Set.image_image]
  exact Set.image_congr fun w _ => heq w

end Zonotope

end GraphicalZonotope
