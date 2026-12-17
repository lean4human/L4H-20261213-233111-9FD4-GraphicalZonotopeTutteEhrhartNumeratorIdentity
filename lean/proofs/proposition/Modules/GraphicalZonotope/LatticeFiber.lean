import GraphicalZonotope.CompactFiber

open Set
open scoped Pointwise

namespace GraphicalZonotope

/-- A real interval contains the same integer points as its rounded integral interval. -/
theorem integer_points_Icc (a b : ℝ) :
    ((fun z : ℤ => (z : ℝ)) ⁻¹' Icc a b) = Icc ⌈a⌉ ⌊b⌋ := by
  ext z
  exact and_congr Int.ceil_le.symm Int.le_floor.symm

/-- Integer points in a bounded coordinate box form a finite set. -/
theorem lattice_points_finite {V : Type*} [Finite V] {K : Set (V → ℝ)}
    (hK : IsCompact K) : {z : V → ℤ | (fun v => (z v : ℝ)) ∈ K}.Finite := by
  by_cases hne : K.Nonempty
  · have hb (v : V) : ∃ a b : ℝ, ∀ x ∈ K, a ≤ x v ∧ x v ≤ b := by
      obtain ⟨x, _, hmin⟩ :=
        hK.exists_isMinOn hne (continuous_apply v).continuousOn
      obtain ⟨y, _, hmax⟩ :=
        hK.exists_isMaxOn hne (continuous_apply v).continuousOn
      exact ⟨x v, y v, fun _ hz => ⟨hmin hz, hmax hz⟩⟩
    choose a b hχ using hb
    have hf : (Set.univ.pi fun v => Icc (⌈a v⌉ : ℤ) ⌊b v⌋).Finite :=
      Set.Finite.pi (fun _ => finite_Icc _ _)
    refine hf.subset fun z hz => Set.mem_pi.mpr fun v _ => ?_
    exact ⟨Int.ceil_le.mpr (hχ v _ hz).1, Int.le_floor.mpr (hχ v _ hz).2⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact finite_empty

private noncomputable def verticalProjection (V : Type*) : ((V → ℝ) × ℝ) →L[ℝ] (V → ℝ) :=
  ContinuousLinearMap.fst ℝ (V → ℝ) ℝ

private noncomputable def verticalCoordinate (V : Type*) : ((V → ℝ) × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (V → ℝ) ℝ

private theorem vertical_range_eq {V : Type*} (K : Set ((V → ℝ) × ℝ)) (y : V → ℝ) :
    verticalCoordinate V '' (K ∩ verticalProjection V ⁻¹' {y}) =
      {z : ℝ | (y, z) ∈ K} := by
  ext z
  constructor
  · rintro ⟨⟨x, w⟩, ⟨hx, hxy⟩, rfl⟩
    change x = y at hxy
    subst x
    exact hx
  · intro hz
    exact ⟨(y, z), ⟨hz, rfl⟩, rfl⟩

/-- Adding a vertical interval adds exactly its integral length over each occupied base point. -/
theorem vertical_fiber_count {V : Type*} {K : Set ((V → ℝ) × ℝ)}
    (hcompact : IsCompact K) (hconvex : Convex ℝ K) {y : V → ℝ}
    (hy : y ∈ Prod.fst '' K) (t : ℕ) :
    Nat.card {z : ℤ // (y, (z : ℝ)) ∈ K + (fun r : ℝ => ((0 : V → ℝ), r)) '' Icc 0 t} =
      Nat.card {z : ℤ // (y, (z : ℝ)) ∈ K} + t := by
  obtain ⟨a, b, hab, h⟩ :=
    linear_fiber_values_eq_Icc (verticalProjection V) (verticalCoordinate V) hcompact hconvex hy
  have hbefore := h
  rw [vertical_range_eq] at hbefore
  have hafter :=
    linear_fiber_add_segment (verticalProjection V) (verticalCoordinate V) K
      (d := (0, 1)) (by rfl) (by rfl) y (t : ℝ)
  have hsegment : (fun r : ℝ => r • ((0 : V → ℝ), (1 : ℝ))) =
      fun r : ℝ => ((0 : V → ℝ), r) := by
    funext r
    simp [smul_eq_mul]
  rw [hsegment, vertical_range_eq, h, Set.Icc_add_Icc hab (Nat.cast_nonneg t),
    add_zero] at hafter
  change Nat.card ((fun z : ℤ => (z : ℝ)) ⁻¹'
    {z : ℝ | (y, z) ∈ K + (fun r : ℝ => ((0 : V → ℝ), r)) '' Icc 0 t}) =
      Nat.card ((fun z : ℤ => (z : ℝ)) ⁻¹' {z : ℝ | (y, z) ∈ K}) + t
  rw [hbefore, hafter, integer_points_Icc, integer_points_Icc]
  have intCard (l u : ℤ) :
      Nat.card (Icc l u : Set ℤ) = (Finset.Icc l u).card := by
    rw [← Finset.coe_Icc]
    have hf : Nat.card (↑(Finset.Icc l u) : Set ℤ) =
        Nat.card ↥(Finset.Icc l u) := Nat.card_congr (Equiv.refl _)
    rw [hf, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [intCard, intCard]
  exact integer_fiber_card a b hab t

end GraphicalZonotope
