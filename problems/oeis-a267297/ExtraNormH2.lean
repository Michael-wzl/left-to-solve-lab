/- Appended to ExtraNorm, the earlier prime-index lemma and the four pinned
   upstream definitions by check_extra_norm.py --lean. -/
namespace LeftToSolveLab.ExtraNorm

open LeftToSolveLab.PinnedH2

/-- The exact universal statement, with the ordinary prime tests retained. -/
theorem gaussian_reduction : H2 ↔
    ∀ k : ℕ, 7 ≤ k → Odd k → (2*k-1).Prime → (2*k+1).Prime →
      HasExtra (lower k) ∨ HasExtra (upper k) := by
  constructor
  · intro h k hk ho _ _
    exact (pell_criterion hk ho).mpr (h k hk ho)
  · intro h k hk ho pair
    have hl : Nat.Prime (2*k-1) :=
      LeftToSolveLab.A267297.pell_prime_index (by omega) pair.1
    have hu : Nat.Prime (2*k+1) :=
      LeftToSolveLab.A267297.pell_prime_index (by omega) pair.2
    exact (pell_criterion hk ho).mp (h k hk ho hl hu) pair

theorem joint_reduction : H2 ↔
    ∀ k : ℕ, 7 ≤ k → Odd k → (2*k-1).Prime → (2*k+1).Prime →
      JointExtra (lower k) (upper k) := by
  rw [gaussian_reduction]
  constructor <;> intro h k hk ho hp hq
  · exact (joint_criterion hk ho).mpr (h k hk ho hp hq)
  · exact (joint_criterion hk ho).mp (h k hk ho hp hq)

theorem interior_reduction : H2 ↔
    ∀ k : ℕ, 7 ≤ k → Odd k → (2*k-1).Prime → (2*k+1).Prime → Interior k := by
  rw [joint_reduction]
  constructor <;> intro h k hk ho hp hq
  · exact (interior_criterion hk ho).mp (h k hk ho hp hq)
  · exact (interior_criterion hk ho).mpr (h k hk ho hp hq)

#print axioms interior_reduction
#print axioms gaussian_reduction
#print axioms joint_reduction
end LeftToSolveLab.ExtraNorm
