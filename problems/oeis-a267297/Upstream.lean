/- Appended by check.sh to the pinned R1 source so its private lemmas are in scope. -/

open OMA.S_oeis_a267297
open OMA.R_oeis_a267297_R1

namespace LeftToSolveLab.A267297

/-- The original A267297 membership predicate throughout the divisor-only interval. -/
theorem membership_138895_to_139559 {k : ℕ} (lo : 138895 ≤ k) (hi : k ≤ 139559) :
    P (squareTri k) := by
  apply (classified (by omega : 2 ≤ k)).2
  rw [left_pell (by omega), right_pell]
  exact no_prime_pair_138895_to_139559 lo hi

/-- In the larger interval, any exception must be one of the five remaining tests. -/
theorem exception_in_interval {k : ℕ} (lo : 138549 ≤ k) (hi : k ≤ 140000)
    (hex : ¬ P (squareTri k)) : 2*k-1 ∈ residual := by
  have h := (classified (by omega : 2 ≤ k)).not.mp hex
  rw [not_not, left_pell (by omega), right_pell] at h
  exact interval_reduction lo hi h.1 h.2

theorem membership_except_five {k : ℕ} (lo : 138549 ≤ k) (hi : k ≤ 140000)
    (h : 2*k-1 ∉ residual) : P (squareTri k) := by
  by_contra hex
  exact h (exception_in_interval lo hi hex)

private theorem witness_membership {s : ℕ} (h : hasWitness s) : P (s^2) := by
  obtain ⟨t, i, j, ht, hi, hij, hsum⟩ := h
  exact ⟨⟨⟨s, pow_two s⟩, t, ht⟩, i, j, hi, by omega, by omega, by omega, hsum⟩

/-- One large case with actual summands, using the original A267297 predicate. -/
theorem explicit_membership_138630 : P ((pell (2*138630) / 2)^2) :=
  witness_membership square_triangular_witness_138630

#print axioms membership_138895_to_139559
#print axioms exception_in_interval
#print axioms membership_except_five
#print axioms explicit_membership_138630

end LeftToSolveLab.A267297
