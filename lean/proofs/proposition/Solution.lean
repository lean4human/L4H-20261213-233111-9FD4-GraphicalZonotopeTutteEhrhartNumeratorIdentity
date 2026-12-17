import Target
import GraphicalZonotope.TutteCoefficients
import GraphicalZonotope.EndpointCoordinates

theorem wishpool_solution : wishpool_target_prop := by
  intro n m endpoints
  congr 1
  funext t
  rw [jzTutteValues_eq_sum]
  exact GraphicalZonotope.exact_lattice_formula n m endpoints t
