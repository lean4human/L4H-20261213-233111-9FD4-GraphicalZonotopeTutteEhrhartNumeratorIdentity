import GraphicalZonotope.EdgeZonotope

open Set
open scoped Pointwise

namespace GraphicalZonotope

section Lattice

variable {E V : Type*} [DecidableEq V]

noncomputable def centeredCount (g : E → V × V) (A : Finset E) (t : ℕ) : ℕ :=
  Nat.card {z : V → ℤ // (fun a => (z a : ℝ)) ∈ centeredZonotope g A t}

private theorem lattice_split_count {u v : V} (h : v ≠ u) (K : Set (V → ℝ)) :
    Nat.card {z : V → ℤ // (fun a => (z a : ℝ)) ∈ K} =
      Nat.card {z : (Other u → ℤ) × ℤ //
        ((fun a => (z.1 a : ℝ)), (z.2 : ℝ)) ∈ splitLinear h '' K} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (splitEquiv h)
  intro z
  change _ ↔ ((fun a => (((splitCoordinates h z).1 a) : ℝ)),
    ((splitCoordinates h z).2 : ℝ)) ∈ _
  rw [← split_cast, ← splitLinear_apply]
  constructor
  · exact fun hz => ⟨_, hz, rfl⟩
  · rintro ⟨x, hx, heq⟩
    simp only [splitLinear_apply] at heq
    have he : x = (fun a => (z a : ℝ)) :=
      (splitEquiv (A := ℝ) h).injective (show splitCoordinates h x = _ from heq)
    exact he ▸ hx

private theorem split_insert_vertical [DecidableEq E] (g : E → V × V) (A : Finset E)
    {i : E} (hi : i ∉ A) (hnonloop : (g i).1 ≠ (g i).2) (t : ℕ) :
    splitLinear hnonloop '' centeredZonotope g (insert i A) t =
      (splitLinear hnonloop '' centeredZonotope g A t) +
        (fun r : ℝ => ((0 : Other (g i).2 → ℝ), r)) '' Icc 0 t := by
  rw [centeredZonotope_insert g A hi t]
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, hw, _, ⟨s, hs, rfl⟩, rfl⟩ := Set.mem_add.mp hx
    refine Set.mem_add.mpr ⟨_, ⟨w, hw, rfl⟩, _, ⟨s, hs, rfl⟩, ?_⟩
    rw [map_add, map_smul, split_edge_vertical]
    simp [smul_eq_mul]
  · intro hp
    obtain ⟨_, ⟨w, hw, rfl⟩, _, ⟨s, hs, rfl⟩, rfl⟩ := Set.mem_add.mp hp
    refine ⟨w + s • edgeVector (g i).1 (g i).2, Set.add_mem_add hw ⟨s, hs, rfl⟩, ?_⟩
    rw [map_add, map_smul, split_edge_vertical]
    simp [smul_eq_mul]

/-- A nonloop edge gives deletion–contraction for the integer lattice count. -/
theorem centeredCount_insert_nonloop [DecidableEq E] [Finite V] (g : E → V × V)
    (A : Finset E) {i : E} (hi : i ∉ A) (hnonloop : (g i).1 ≠ (g i).2) (t : ℕ) :
    centeredCount g (insert i A) t =
      centeredCount g A t + centeredCount (contractedEdges g hnonloop) A t * t := by
  let K := splitLinear hnonloop '' centeredZonotope g A t
  have hK : IsCompact K :=
    (centeredZonotope_isCompact g A t).image (splitLinear hnonloop).continuous
  have hc : Convex ℝ K :=
    (centeredZonotope_convex g A t).linear_image (splitLinear hnonloop).toLinearMap
  unfold centeredCount
  rw [lattice_split_count hnonloop, lattice_split_count hnonloop (centeredZonotope g A t),
    split_insert_vertical g A hi hnonloop t]
  have hcount := lattice_count_add_vertical hK hc t
  change _ = _ + Nat.card {y : Other (g i).2 → ℤ //
    (fun a => (y a : ℝ)) ∈ Prod.fst '' (splitLinear hnonloop '' centeredZonotope g A t)} * t
    at hcount
  rw [project_centeredZonotope] at hcount
  exact hcount

theorem centeredCount_insert_loop [DecidableEq E] (g : E → V × V)
    (A : Finset E) {i : E} (hi : i ∉ A) (hloop : (g i).1 = (g i).2) (t : ℕ) :
    centeredCount g (insert i A) t = centeredCount g A t := by
  unfold centeredCount
  rw [centeredZonotope_insert g A hi t]
  have hzero : (fun r : ℝ => r • edgeVector (g i).1 (g i).2) '' Icc 0 (t : ℝ) =
      ({0} : Set (V → ℝ)) := by
    ext w
    constructor
    · rintro ⟨s, _, rfl⟩
      simp [hloop, edgeVector]
    · rintro (rfl : w = 0)
      exact ⟨0, ⟨le_rfl, Nat.cast_nonneg _⟩, by simp⟩
  rw [hzero]
  change Nat.card {z : V → ℤ // (fun a => (z a : ℝ)) ∈ centeredZonotope g A t + 0} = _
  rw [add_zero]

@[simp] theorem centeredCount_empty (g : E → V × V) (t : ℕ) :
    centeredCount g ∅ t = 1 := by
  classical
  unfold centeredCount
  rw [centeredZonotope_empty]
  let z : {z : V → ℤ // (fun a => (z a : ℝ)) ∈ ({0} : Set (V → ℝ))} :=
    ⟨0, by simp; rfl⟩
  have hz (w : {z : V → ℤ // (fun a => (z a : ℝ)) ∈ ({0} : Set (V → ℝ))}) :
      w = z := by
    have h : (fun a => ((w : V → ℤ) a : ℝ)) = 0 := w.property
    apply Subtype.ext
    funext a
    have ha := congrFun h a
    simp at ha
    exact ha
  let _ : Unique {z : V → ℤ // (fun a => (z a : ℝ)) ∈ ({0} : Set (V → ℝ))} :=
    ⟨⟨z⟩, hz⟩
  exact Nat.card_unique

end Lattice

end GraphicalZonotope
