import GraphicalZonotope.LatticeCount

open Set
open scoped Pointwise

namespace GraphicalZonotope

section Coordinates

variable {V : Type*} [DecidableEq V] {u v : V}

abbrev Other (u : V) := {a : V // a ≠ u}

def contraction (h : v ≠ u) (a : V) : Other u :=
  if ha : a = u then ⟨v, h⟩ else ⟨a, ha⟩

@[simp] theorem contraction_omitted (h : v ≠ u) : contraction h u = ⟨v, h⟩ := by
  simp [contraction]

@[simp] theorem contraction_other (h : v ≠ u) (a : Other u) : contraction h a = a := by
  simp [contraction, a.property]

/-- Sum the coordinates at two identified vertices and keep the omitted coordinate. -/
def splitCoordinates {A : Type*} [AddGroup A] (_h : v ≠ u) (x : V → A) :
    (Other u → A) × A :=
  (fun a => x a + if (a : V) = v then x u else 0, x u)

def joinCoordinates {A : Type*} [AddGroup A] (_h : v ≠ u) (x : (Other u → A) × A) :
    V → A :=
  fun a => if ha : a = u then x.2
    else x.1 ⟨a, ha⟩ - if a = v then x.2 else 0

noncomputable def splitEquiv {A : Type*} [AddGroup A] (h : v ≠ u) :
    (V → A) ≃ (Other u → A) × A where
  toFun := splitCoordinates h
  invFun := joinCoordinates h
  left_inv x := by
    funext a
    by_cases ha : a = u
    · subst a
      simp [splitCoordinates, joinCoordinates]
    · simp [splitCoordinates, joinCoordinates, ha]
  right_inv x := by
    apply Prod.ext
    · funext a
      simp [splitCoordinates, joinCoordinates, a.property]
    · simp [splitCoordinates, joinCoordinates]

theorem split_cast (h : v ≠ u) (x : V → ℤ) :
    splitCoordinates h (fun a => (x a : ℝ)) =
      ((fun a => ((splitCoordinates h x).1 a : ℝ)), ((splitCoordinates h x).2 : ℝ)) := by
  apply Prod.ext
  · funext a
    by_cases ha : (a : V) = v <;> simp [splitCoordinates, ha]
  · rfl

noncomputable def splitLinear (_h : v ≠ u) :
    (V → ℝ) →L[ℝ] (Other u → ℝ) × ℝ :=
  (ContinuousLinearMap.pi (fun a : Other u =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) a +
      if (a : V) = v then ContinuousLinearMap.proj u else 0)).prod (ContinuousLinearMap.proj u)

@[simp] theorem splitLinear_apply (h : v ≠ u) (x : V → ℝ) :
    splitLinear h x = splitCoordinates h x := by
  apply Prod.ext
  · funext a
    by_cases ha : (a : V) = v <;> simp [splitLinear, splitCoordinates, ha]
  · rfl

noncomputable def vertexVector {A : Type*} [Zero A] [One A] (a : V) : V → A :=
  fun b => if b = a then 1 else 0

noncomputable def edgeVector {A : Type*} [AddGroup A] [One A] (a b : V) : V → A :=
  vertexVector b - vertexVector a

theorem split_vertex_project (h : v ≠ u) (a : V) :
    (splitLinear h (vertexVector a)).1 = vertexVector (contraction h a) := by
  rw [splitLinear_apply]
  funext b
  by_cases ha : a = u
  · subst a
    have hb : ((b : V) = v) ↔ b = (⟨v, h⟩ : Other u) :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp [splitCoordinates, vertexVector, b.property, hb]
  · have hb : ((b : V) = a) ↔ b = (⟨a, ha⟩ : Other u) :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp [splitCoordinates, contraction, vertexVector, ha, Ne.symm ha, hb]

theorem split_edge_project (h : v ≠ u) (a b : V) :
    (splitLinear h (edgeVector a b)).1 =
      edgeVector (contraction h a) (contraction h b) := by
  change (splitLinear h (vertexVector b - vertexVector a)).1 = _
  rw [map_sub, Prod.fst_sub, split_vertex_project, split_vertex_project]
  rfl

theorem split_edge_vertical (h : v ≠ u) :
    splitLinear h (edgeVector v u) = (0, 1) := by
  apply Prod.ext
  · rw [split_edge_project]
    simp [edgeVector, contraction, h]
  · rw [splitLinear_apply]
    simp [splitCoordinates, edgeVector, vertexVector, Ne.symm h]

end Coordinates

end GraphicalZonotope
