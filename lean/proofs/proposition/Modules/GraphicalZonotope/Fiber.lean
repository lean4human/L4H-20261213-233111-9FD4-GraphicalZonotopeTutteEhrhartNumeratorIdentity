import Mathlib

namespace GraphicalZonotope

/-- Extending a nonempty real interval by an integer adds exactly that many integer points. -/
theorem integer_fiber_card (a b : ℝ) (hab : a ≤ b) (t : ℕ) :
    (Finset.Icc (⌈a⌉ : ℤ) (⌊b + t⌋ : ℤ)).card =
      (Finset.Icc (⌈a⌉ : ℤ) (⌊b⌋ : ℤ)).card + t := by
  have h : (⌈a⌉ : ℤ) ≤ (⌊b⌋ : ℤ) + 1 := by
    rw [Int.ceil_le]
    push_cast
    exact hab.trans (Int.lt_floor_add_one b).le
  rw [Int.floor_add_natCast, Int.card_Icc, Int.card_Icc]
  omega

end GraphicalZonotope
