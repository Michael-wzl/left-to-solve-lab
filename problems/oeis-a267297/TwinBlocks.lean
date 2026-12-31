import Mathlib.Tactic

/-! Algebra for the two consecutive factors in the twin Pell half powers.
See twin-blocks.md for the number-theoretic inputs and applications. -/

namespace LeftToSolveLab.TwinBlocks

/-- Taking a power coprime to n preserves either return ratio.
The two iff hypotheses specify the sets of return times after powering. -/
theorem projection {n r s u v G : ℕ} (h : n.Coprime G)
    (hu : ∀ a, u ∣ a ↔ r ∣ G*a) (hv : ∀ a, v ∣ a ↔ s ∣ G*a) :
    (r = s → u = v) ∧ (r = n*s → u = n*v) := by
  constructor
  · intro he
    apply Nat.dvd_antisymm
    · exact (hu v).mpr (he ▸ (hv v).mp (dvd_refl v))
    · apply (hv u).mpr
      rw [← he]
      exact (hu u).mp (dvd_refl u)
  · intro he
    rw [he] at hu
    apply Nat.dvd_antisymm
    · apply (hu _).mpr
      rw [show G*(n*v) = n*(G*v) by ring]
      exact mul_dvd_mul_left n ((hv _).mp (dvd_refl v))
    · have hd := (hu _).mp (dvd_refl u)
      have hn := h.dvd_of_dvd_mul_left ((dvd_mul_right n s).trans hd)
      by_cases hn0 : n = 0
      · subst n
        simpa using hn
      obtain ⟨b,rfl⟩ := hn
      rw [show G*(n*b) = n*(G*b) by ring] at hd
      exact mul_dvd_mul_left n ((hv b).mpr (Nat.dvd_of_mul_dvd_mul_left
        (Nat.pos_of_ne_zero hn0) hd))

/-- For the two neighbours, use G=F+1, f | F, g | G. -/
theorem split_test {A : Type*} [Group A] (w : A) {F G f g : ℕ}
    (hc : G = F+1) (hf : f ∣ F) (hg : g ∣ G) :
    w^(f*g) = 1 ↔ (w^G)^f = 1 ∧ (w^F)^g = 1 := by
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := hf
    obtain ⟨v, rfl⟩ := hg
    constructor
    · rw [← pow_mul, show g*v*f = f*g*v by ring, pow_mul, h, one_pow]
    · rw [← pow_mul, show f*u*g = f*g*u by ring, pow_mul, h, one_pow]
  · rintro ⟨h₁, h₂⟩
    have hh : w^(G*(f*g)) = 1 := by rw [pow_mul, pow_mul, h₁, one_pow]
    have hj : w^(F*(f*g)) = 1 := by
      rw [show F*(f*g) = F*g*f by ring, pow_mul, pow_mul, h₂, one_pow]
    rwa [hc, add_mul, one_mul, pow_add, hj, one_mul] at hh

theorem factors (a h : ℤ) (hn : a^2-2*h^2 = -1) :
    (2*h-a)*(a+h) = a*h+1 ∧ (a-h)*(a+2*h) = a*h-1 := by
  constructor <;> nlinarith

/-- B is the P component, C is the A component. -/
theorem forms (B C : ℤ) :
    2*B^2-4*B*C+C^2 = (C-2*B)^2-2*B^2 ∧
    2*B*C+(2*B^2-4*B*C+C^2) = B^2+(C-B)^2 := by
  constructor <;> ring

private theorem nonsquare (x y : ℤ) (hy : y ≠ 0) : x^2 ≠ 2*y^2 := by
  intro he
  have e : (x : ℝ)^2 = 2*(y : ℝ)^2 := by exact_mod_cast he
  have h : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  have t : ((x : ℝ)/y)^2 = (Real.sqrt 2)^2 := by
    rw [div_pow, e, mul_div_cancel_right₀ _ (pow_ne_zero 2 h), Real.sq_sqrt (by norm_num)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with ht | ht
  · exact irrational_sqrt_two.ne_rational x y ht.symm
  · apply irrational_sqrt_two.ne_rational (-x) y
    rw [Int.cast_neg, neg_div, ht, neg_neg]

/-- The two possible integral forms have no nonzero rational zero. -/
theorem nonzero {a b u v : ℤ} (hab : a=2 ∧ b=1 ∨ a=1 ∧ b=2)
    (hu : u ≠ 0) : a*u^2-4*u*v+b*v^2 ≠ 0 := by
  intro he
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply nonsquare (v-2*u) u hu
    linarith
  · by_cases hv : v = 0
    · subst v
      simp [hu] at he
    apply nonsquare (u-2*v) v hv
    linarith

/-- Exact scaled form. D is the signed sum of the two factors minus two. -/
theorem defect {a b B C L U V D ε : ℤ} (hs : ε^2 = 1)
    (hn : a*B^2-4*B*C+b*C^2 = ε)
    (hu : L^2*U = 2*ε*B^2) (hv : L^2*V = 2*ε*B*C-D) :
    L^4*(a*U^2-4*U*V+b*V^2) =
      4*ε*B^2 + 4*ε*B*(2*B-b*C)*D + b*D^2 := by
  calc
    _ = a*(L^2*U)^2 - 4*(L^2*U)*(L^2*V) + b*(L^2*V)^2 := by ring
    _ = 4*ε^2*B^2*(a*B^2-4*B*C+b*C^2) +
        4*ε*B*(2*B-b*C)*D + b*D^2 := by rw [hu,hv]; ring
    _ = _ := by rw [hs,hn]; ring

/-- Combine the three coefficient bounds in the scaled form. -/
theorem fourth {L Q D R x y z : ℤ} (hr : R ≠ 0)
    (he : L^4*R = x + y*D + z*D^2)
    (hx : |x| ≤ 8*Q) (hy : |y| ≤ 12*Q) (hz : |z| ≤ 2) (hd : |D| ≤ Q) :
    L^4 ≤ Q*(8+14*|D|) := by
  have hq : 0 ≤ Q := le_trans (abs_nonneg _) hd
  calc
    L^4 ≤ |L^4| * |R| := by
      rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ L^4)]
      exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hr)
    _ = |x + y*D + z*D^2| := by rw [← abs_mul, he]
    _ ≤ |x| + |y| * |D| + |z| * |D|^2 := by
      rw [← abs_pow, ← abs_mul, ← abs_mul]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ 8*Q + (12*Q)*|D| + 2*(Q*|D|) := by
      rw [sq]
      gcongr
    _ = _ := by ring

theorem fifth {L Q m t D : ℤ} (hm : 30 ≤ m) (ht : m ≤ t)
    (hp : Q = m*t) (hl : 0 ≤ L) (hm' : L ≤ m+1)
    (hd : |D| ≤ m+t+2) (h4 : L^4 ≤ Q*(8+14*|D|)) : L^5 < 32*Q^2 := by
  have hq : 0 < Q := by rw [hp]; exact mul_pos (by omega) (by omega)
  have hh : (8+14*|D|)*L < 32*Q := by
    calc
      _ ≤ (8+14*(m+t+2))*(m+1) := by gcongr; omega
      _ < 32*Q := by
        rw [hp]
        nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ m by omega),
          mul_nonneg (show 0 ≤ t-30 by omega) (show 0 ≤ m-30 by omega)]
  rw [show L^5 = L^4*L by ring]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h4 hl)
  rw [mul_assoc, show 32*Q^2 = Q*(32*Q) by ring]
  exact mul_lt_mul_of_pos_left hh hq


/-- If L divides a component and a signed factor minus 1, the signed
cofactor minus 1 is also a multiple of L. -/
theorem other_factor {B C L m t ε σ : ℤ}
    (hq : m*t = 2*B*C+ε) (hs : σ^2 = 1) (he : ε^2 = 1)
    (hb : L ∣ B) (hm : L ∣ σ*m-1) : L ∣ ε*σ*t-1 := by
  have h : ε*σ*t-1 = (ε*σ)*(2*σ*B*C - (σ*m-1)*t) := by
    linear_combination ε*σ^2*hq + ε^2*hs + he
  rw [h]
  exact dvd_mul_of_dvd_right (dvd_sub
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _) (dvd_mul_of_dvd_left hm _)) _

/-- A proper-factor bound for the two Pell components, with the factors
ordered by size and the component put first in the form. -/
theorem proper_factor {a b B C L m t ε σ : ℤ}
    (hab : a=2 ∧ b=1 ∨ a=1 ∧ b=2)
    (hB : 0 < B) (hL : 0 < L)
    (hm : 30 ≤ m) (ht : m ≤ t) (hs : σ^2 = 1) (he : ε^2 = 1)
    (hq : m*t = 2*B*C+ε) (hn : a*B^2-4*B*C+b*C^2 = ε)
    (hb : L ∣ B) (hz : L ∣ σ*m-1) :
    L^4 ≤ m*t*(8+14*|σ*m+ε*σ*t-2|) ∧ L^5 < 32*(m*t)^2 := by
  have hσ : |σ| = 1 := by
    rcases sq_eq_one_iff.mp hs with h|h <;> rw [h] <;> norm_num
  have hε : |ε| = 1 := by
    rcases sq_eq_one_iff.mp he with h|h <;> rw [h] <;> norm_num
  have hother := other_factor hq hs he hb hz
  have hm' : L ≤ m+1 := by
    have hne : σ*m-1 ≠ 0 := by
      rcases sq_eq_one_iff.mp hs with h|h <;> rw [h] <;> omega
    have hh : L ≤ |σ*m-1| := by
      apply Int.le_of_dvd (abs_pos.mpr hne)
      rcases le_total 0 (σ*m-1) with h|h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h, dvd_neg]
    apply hh.trans
    apply (abs_sub _ _).trans
    rw [abs_mul, hσ, abs_of_nonneg (by omega : 0 ≤ m), abs_one, one_mul]
  obtain ⟨d,hd⟩ := hb
  obtain ⟨X,hx⟩ := hz
  obtain ⟨Y,hy⟩ := hother
  let D := σ*m+ε*σ*t-2
  have hD : |D| ≤ m+t+2 := by
    apply (abs_sub _ _).trans
    have ha := abs_add_le (σ*m) (ε*σ*t)
    rw [abs_mul, abs_mul, abs_mul ε, hσ, hε, abs_of_nonneg (by omega : 0 ≤ m),
        abs_of_nonneg (by omega : 0 ≤ t)] at ha
    rw [abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2)]
    omega
  have hdq : |D| ≤ m*t := by
    apply hD.trans
    nlinarith [mul_nonneg (show 0 ≤ m-30 by omega) (show 0 ≤ t-30 by omega)]
  have hU : L^2*(2*ε*d^2) = 2*ε*B^2 := by rw [hd]; ring
  have hV : L^2*(X*Y) = 2*ε*B*C-D := by
    rw [show L^2*(X*Y) = (L*X)*(L*Y) by ring, ← hx, ← hy]
    unfold D
    linear_combination ε*σ^2*hq + ε^2*hs + he + 2*ε*B*C*hs
  have hd' : d ≠ 0 := by intro h; rw [h,mul_zero] at hd; omega
  have he' : ε ≠ 0 := by intro h; rw [h] at he; norm_num at he
  have hu : 2*ε*d^2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) he') (pow_ne_zero 2 hd')
  have hr := nonzero (v := X*Y) hab hu
  have hx' : |4*ε*B^2| ≤ 8*(m*t) := by
    rw [abs_mul, abs_mul, hε, abs_of_nonneg (sq_nonneg B)]
    norm_num
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      nlinarith [sq_nonneg (C-B), sq_nonneg (B-2*C)]
  have hy' : |4*ε*B*(2*B-b*C)| ≤ 12*(m*t) := by
    rw [mul_assoc (4*ε), abs_mul, abs_mul 4, hε]
    norm_num
    have hi : |B*(2*B-b*C)| ≤ 3*(m*t) := by
      apply abs_le.mpr
      rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> constructor <;>
        nlinarith [sq_nonneg (B-C), sq_nonneg (2*B-3*C), sq_nonneg (B-2*C),
          sq_nonneg (2*B-C), sq_nonneg (B-3*C)]
    rw [abs_mul] at hi
    linarith
  have hz' : |b| ≤ 2 := by rcases hab with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  have h4 := fourth hr (defect he hn hU hV) hx' hy' hz' hdq
  exact ⟨h4, fifth hm ht rfl hL.le hm' hD h4⟩

#print axioms projection
#print axioms split_test
#print axioms proper_factor

end LeftToSolveLab.TwinBlocks
