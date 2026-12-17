import GraphicalZonotope.Fiber

open Set
open scoped Pointwise

namespace GraphicalZonotope

/-- A nonempty compact convex subset of the real line is a closed interval. -/
theorem compact_convex_eq_Icc {s : Set ℝ}
    (hcompact : IsCompact s) (hconvex : Convex ℝ s) (hne : s.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ s = Icc a b := by
  obtain ⟨a, ha, hmin⟩ := hcompact.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨b, hb, hmax⟩ := hcompact.exists_isMaxOn hne continuous_id.continuousOn
  refine ⟨a, b, hmin hb, Subset.antisymm ?_ ?_⟩
  · exact fun _ hx => ⟨hmin hx, hmax hx⟩
  · exact (convex_iff_ordConnected.mp hconvex).out ha hb

/-- The real values in a fiber of a compact convex set under linear projection. -/
theorem linear_fiber_values_eq_Icc
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [T1Space F]
    (project : E →L[ℝ] F) (coordinate : E →L[ℝ] ℝ) {K : Set E}
    (hcompact : IsCompact K) (hconvex : Convex ℝ K) {y : F}
    (hy : y ∈ project '' K) :
    ∃ a b : ℝ, a ≤ b ∧ coordinate '' (K ∩ project ⁻¹' {y}) = Icc a b := by
  apply compact_convex_eq_Icc
  · exact (hcompact.inter_right (isClosed_singleton.preimage project.continuous)).image
      coordinate.continuous
  · exact (hconvex.inter ((convex_singleton y).linear_preimage project.toLinearMap)).linear_image
      coordinate.toLinearMap
  · obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨coordinate x, x, ⟨hx, hxy⟩, rfl⟩

/-- Adding a translated segment from the kernel extends the coordinate range by its length. -/
theorem linear_fiber_add_segment
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (project : E →L[ℝ] F) (coordinate : E →L[ℝ] ℝ) (K : Set E)
    {d : E} (hp : project d = 0) (hc : coordinate d = 1) (y : F) (t : ℝ) :
    coordinate '' ((K + (fun r : ℝ => r • d) '' Icc 0 t) ∩ project ⁻¹' {y}) =
      coordinate '' (K ∩ project ⁻¹' {y}) + Icc 0 t := by
  ext z
  constructor
  · rintro ⟨x, ⟨hx, hxy⟩, rfl⟩
    obtain ⟨u, hu, _, ⟨r, hr, rfl⟩, rfl⟩ := Set.mem_add.mp hx
    have hpy : project u = y := by
      change project (u + r • d) = y at hxy
      simpa [hp] using hxy
    exact Set.mem_add.mpr ⟨coordinate u, ⟨u, ⟨hu, hpy⟩, rfl⟩, r, hr, by simp [hc]⟩
  · intro hz
    obtain ⟨_, ⟨u, ⟨hu, hpy⟩, rfl⟩, r, hr, rfl⟩ := Set.mem_add.mp hz
    refine ⟨u + r • d, ⟨Set.add_mem_add hu ⟨r, hr, rfl⟩, ?_⟩, by simp [hc]⟩
    change project (u + r • d) = y
    change project u = y at hpy
    simp [hp, hpy]

end GraphicalZonotope
