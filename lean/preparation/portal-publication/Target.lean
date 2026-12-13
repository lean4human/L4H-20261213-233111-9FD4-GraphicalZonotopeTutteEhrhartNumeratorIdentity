import Mathlib

open scoped BigOperators

def jzConnectivity {n m : ℕ} (endpoints : Fin m → Fin n × Fin n)
    (edges : Finset (Fin m)) : Setoid (Fin n) where
  r u v := ∀ R : Setoid (Fin n),
    (∀ e ∈ edges, R.r (endpoints e).1 (endpoints e).2) → R.r u v
  iseqv := {
    refl := by
      intro u R hR
      exact R.iseqv.refl u
    symm := by
      intro u v huv R hR
      exact R.iseqv.symm (huv R hR)
    trans := by
      intro u v w huv hvw R hR
      exact R.iseqv.trans (huv R hR) (hvw R hR)
  }

noncomputable def jzRank {n m : ℕ} (endpoints : Fin m → Fin n × Fin n)
    (edges : Finset (Fin m)) : ℕ :=
  n - Nat.card (Quotient (jzConnectivity endpoints edges))

noncomputable def jzLatticeCount {n m : ℕ} (endpoints : Fin m → Fin n × Fin n)
    (t : ℕ) : ℕ :=
  Nat.card {x : Fin n → ℤ // ∃ weights : Fin m → ℝ,
    (∀ e, 0 ≤ weights e ∧ weights e ≤ (t : ℝ)) ∧
    ∀ v, (x v : ℝ) =
      ∑ e : Fin m,
        (if (endpoints e).1 = (endpoints e).2 then 0 else
          (if v = (endpoints e).1 then (t : ℝ) - weights e else 0) +
          (if v = (endpoints e).2 then weights e else 0)) }

noncomputable def jzShiftedTutteSlice {n m : ℕ} (endpoints : Fin m → Fin n × Fin n) :
    Polynomial ℤ := by
  classical
  let edges : Finset (Fin m) := Finset.univ
  exact ∑ A ∈ edges.powerset.filter (fun A => jzRank endpoints A = A.card),
    Polynomial.monomial (jzRank endpoints edges - jzRank endpoints A) 1

noncomputable def jzTutteValues (r : ℕ) (Q : Polynomial ℤ) (t : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (r + 1), Q.coeff (r - k) * (t : ℤ) ^ k

noncomputable def jzEhrhartNumerator (r : ℕ) (values : ℕ → ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (r + 1),
    Polynomial.monomial j
      (∑ i ∈ Finset.range (j + 1),
        (-1 : ℤ) ^ i * ((r + 1).choose i : ℤ) * values (j - i))

def wishpool_target_prop : Prop :=
  ∀ (n m : ℕ) (endpoints : Fin m → Fin n × Fin n),
    let r := jzRank endpoints Finset.univ
    jzEhrhartNumerator r (fun t => (jzLatticeCount endpoints t : ℤ)) =
      jzEhrhartNumerator r (jzTutteValues r (jzShiftedTutteSlice endpoints))
