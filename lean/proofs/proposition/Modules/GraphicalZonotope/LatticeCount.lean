import GraphicalZonotope.LatticeFiber

open Set
open scoped Pointwise

namespace GraphicalZonotope

private abbrev integralBase {V : Type*} (z : V → ℤ) : V → ℝ := fun v => z v

/-- Decompose the integral points by their projected integral coordinates. -/
private noncomputable def fiberEquiv {V : Type*} (K : Set ((V → ℝ) × ℝ))
    {P : Set (V → ℝ)} (hP : Prod.fst '' K = P) :
    {z : (V → ℤ) × ℤ // (integralBase z.1, (z.2 : ℝ)) ∈ K} ≃
      Σ y : {y : V → ℤ // integralBase y ∈ P}, {z : ℤ // (integralBase y, (z : ℝ)) ∈ K} where
  toFun z := ⟨⟨z.1.1, hP ▸ ⟨_, z.property, rfl⟩⟩, ⟨z.1.2, z.property⟩⟩
  invFun yz := ⟨(yz.1.1, yz.2.1), yz.2.property⟩
  left_inv z := rfl
  right_inv yz := by
    rcases yz with ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    rfl

private theorem projection_vertical_add {V : Type*} (K : Set ((V → ℝ) × ℝ)) (t : ℕ) :
    Prod.fst '' (K + (fun r : ℝ => ((0 : V → ℝ), r)) '' Icc 0 t) =
      Prod.fst '' K := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, hx, _, ⟨s, _, rfl⟩, rfl⟩ := Set.mem_add.mp hp
    exact ⟨x, hx, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x + (0, 0), Set.add_mem_add hx ?_, by simp⟩
    exact ⟨0, ⟨le_rfl, Nat.cast_nonneg _⟩, rfl⟩

private theorem finiteVerticalFibers {V : Type*} {K : Set ((V → ℝ) × ℝ)} (hK : IsCompact K)
    (y : V → ℝ) : Finite {z : ℤ // (y, (z : ℝ)) ∈ K} := by
  have hcoordinate : IsCompact (Prod.snd '' (K ∩ Prod.fst ⁻¹' {y})) :=
    (hK.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd
  let f : {z : ℤ // (y, (z : ℝ)) ∈ K} →
      {p : Unit → ℤ // (fun v => (p v : ℝ)) ∈ (fun r : ℝ => fun _ : Unit => r) ''
        (Prod.snd '' (K ∩ Prod.fst ⁻¹' {y}))} :=
    fun z => ⟨fun _ => z, ⟨z, ⟨(y, z), ⟨z.property, rfl⟩, rfl⟩, rfl⟩⟩
  have : Finite {p : Unit → ℤ // (fun v => (p v : ℝ)) ∈ (fun r : ℝ => fun _ : Unit => r) ''
        (Prod.snd '' (K ∩ Prod.fst ⁻¹' {y}))} :=
    lattice_points_finite (hcoordinate.image (continuous_pi fun _ => continuous_id))
  exact Finite.of_injective f fun x z h => Subtype.ext (congrFun (congrArg Subtype.val h) ())

/-- A compact convex body gains one interval length of lattice points at each integral base point. -/
theorem lattice_count_add_vertical {V : Type*} [Finite V] {K : Set ((V → ℝ) × ℝ)}
    (hcompact : IsCompact K) (hconvex : Convex ℝ K) (t : ℕ) :
    Nat.card {z : (V → ℤ) × ℤ //
        (integralBase z.1, (z.2 : ℝ)) ∈ K + (fun r : ℝ => ((0 : V → ℝ), r)) '' Icc 0 t} =
      Nat.card {z : (V → ℤ) × ℤ // (integralBase z.1, (z.2 : ℝ)) ∈ K} +
        Nat.card {y : V → ℤ // integralBase y ∈ Prod.fst '' K} * t := by
  classical
  let P := Prod.fst '' K
  let K' := K + (fun r : ℝ => ((0 : V → ℝ), r)) '' Icc 0 t
  let Y := {y : V → ℤ // integralBase y ∈ P}
  have : Finite Y := lattice_points_finite (hcompact.image continuous_fst)
  let _ := Fintype.ofFinite Y
  have hK' : IsCompact K' :=
    hcompact.add (isCompact_Icc.image (continuous_const.prodMk continuous_id))
  have (y : Y) : Finite {z : ℤ // (integralBase y, (z : ℝ)) ∈ K} :=
    finiteVerticalFibers hcompact _
  have (y : Y) : Finite {z : ℤ // (integralBase y, (z : ℝ)) ∈ K'} :=
    finiteVerticalFibers hK' _
  rw [Nat.card_congr (fiberEquiv K' (projection_vertical_add K t)),
    Nat.card_congr (fiberEquiv K rfl), Nat.card_sigma, Nat.card_sigma]
  have hsum :
      (∑ y : Y, Nat.card {z : ℤ // (integralBase y, (z : ℝ)) ∈ K'}) =
        ∑ y : Y, (Nat.card {z : ℤ // (integralBase y, (z : ℝ)) ∈ K} + t) := by
    apply Finset.sum_congr rfl
    intro y _
    exact vertical_fiber_count hcompact hconvex y.property t
  change (∑ y : Y, Nat.card {z : ℤ // (integralBase y, (z : ℝ)) ∈ K'}) =
    (∑ y : Y, Nat.card {z : ℤ // (integralBase y, (z : ℝ)) ∈ K}) + Nat.card Y * t
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_eq_fintype_card]
  simp

end GraphicalZonotope
