import Target

open Polynomial
open scoped BigOperators

theorem jzRank_mono {n m : ℕ} (endpoints : Fin m → Fin n × Fin n)
    {A B : Finset (Fin m)} (hAB : A ⊆ B) :
    jzRank endpoints A ≤ jzRank endpoints B := by
  classical
  let f : Quotient (jzConnectivity endpoints A) →
      Quotient (jzConnectivity endpoints B) :=
    Quotient.map id (fun x y h R hR => h R (fun j hj => hR j (hAB hj)))
  have hf : Function.Surjective f := by
    intro q
    induction q using Quotient.ind with
    | _ x => exact ⟨Quotient.mk _ x, rfl⟩
  have h := Nat.card_le_card_of_surjective f hf
  exact Nat.sub_le_sub_left h _

theorem jzTutteValues_eq_sum {n m : ℕ} (endpoints : Fin m → Fin n × Fin n)
    (t : ℕ) :
    jzTutteValues (jzRank endpoints Finset.univ) (jzShiftedTutteSlice endpoints) t =
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.filter
          (fun A => jzRank endpoints A = A.card), (t : ℤ) ^ A.card := by
  classical
  let r := jzRank endpoints Finset.univ
  let forests := (Finset.univ : Finset (Fin m)).powerset.filter
    (fun A => jzRank endpoints A = A.card)
  change (∑ k ∈ Finset.range (r + 1),
      (∑ A ∈ forests, monomial (r - jzRank endpoints A) (1 : ℤ)).coeff (r - k) *
        (t : ℤ) ^ k) = ∑ A ∈ forests, (t : ℤ) ^ A.card
  simp_rw [finsetSum_coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A hA
  have he : jzRank endpoints A = A.card := (Finset.mem_filter.mp hA).2
  have hr : A.card ≤ r := he ▸ jzRank_mono endpoints (Finset.subset_univ A)
  rw [he, Finset.sum_eq_single A.card]
  · simp
  · intro k hk hne
    have hk' := Finset.mem_range.mp hk
    have hsub : r - A.card ≠ r - k := by omega
    simp [coeff_monomial, hsub]
  · intro hf
    exact False.elim (hf (Finset.mem_range.mpr (by omega)))
