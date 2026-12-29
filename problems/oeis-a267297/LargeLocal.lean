import Mathlib.Tactic

namespace LeftToSolveLab.LargeLocal

/- D = 4 A_u^2 + 2 + e, W = ±4 A_u P_u, where e = ±1.
   The two adjacent indices are 6u ± 1. -/
theorem pell_parameters {a b e t : ℤ} (hn : 2*b^2 = a^2+1) (he : e^2 = 1)
    (ht : t^2 = 1) :
    let D := 4*a^2+2+e
    let W := t*4*a*b
    let A := a*(4*a^2+3)
    let P := b*(4*a^2+1)
    let Q := 2*A^2+1+2*t*A*P
    2*W^2-D^2 = -2*e*D-3 ∧
    2*(Q-e) = D*(D*(D-3*e)+W*(D-2*e)) := by
  dsimp
  constructor
  · linear_combination 16*a^2*t^2 * hn + 16*a^2*(a^2+1)*ht + he
  · linear_combination (12*a^2+6+2*e+4*t*a*b)*he

/-- A quadratic approximation cannot have zero numerator when B is odd. -/
theorem norm_bound {D W A B : ℤ} (hD : 0 < D) (hw : |W| ≤ D)
    (hn : |2*W^2-D^2| ≤ 3*D) (ho : Odd B) :
    D ≤ 2*(|A| + |B|)*|A*D-B*W| + 3*B^2 := by
  have nh : 1 ≤ |2*A^2 - B^2| := by
    obtain ⟨b,hb⟩ := ho.pow (n := 2)
    rw [le_abs]
    omega
  have hs : |A*D+B*W| ≤ (|A| + |B|)*D := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos hD,abs_mul,add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
  have h : D^2 ≤ (2*(|A| + |B|)*|A*D-B*W| + 3*B^2)*D := by
    calc
      _ ≤ |(2*A^2-B^2)*D^2| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg D)]
        exact le_mul_of_one_le_left (sq_nonneg _) nh
      _ = |2*(A*D+B*W)*(A*D-B*W)+B^2*(2*W^2-D^2)| := by congr 1; ring
      _ ≤ _ := by
        apply (abs_add_le _ _).trans
        simp only [abs_mul,abs_of_nonneg (sq_nonneg B),abs_of_pos (show (0:ℤ)<2 by decide)]
        linarith only [mul_le_mul_of_nonneg_right hs (abs_nonneg (A*D-B*W)),
          mul_le_mul_of_nonneg_left hn (sq_nonneg B)]
  rw [sq] at h
  exact le_of_mul_le_mul_right h hD

private theorem reduce_small {D W r h X Y : ℤ}
    (hD : 0 < D) (hw : |W| ≤ D) (hn : |2*W^2-D^2| ≤ 3*D)
    (hr : 1 ≤ r) (ho : Odd r) (hx : 1 ≤ |X|) (hy : |X| ≤ |Y|)
    (hp : |X| * |Y| ≤ 2*r^2*D) (h1 : h*D = r^2*W+r*(X+Y)) :
    |X| ≤ 24*r^5 ∧ |X| * |h| ≤ |X| * r^2+4*r^3 := by
  have hr0 : 0 < r := by omega
  have hx0 : 0 < |X| := by omega
  have h2 : |X| * |h*D-r^2*W| ≤ 4*r^3*D := by
    rw [h1,add_sub_cancel_left,abs_mul,abs_of_pos hr0]
    have ht : |X+Y| ≤ 2*|Y| := by linarith only [abs_add_le X Y,hy]
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ r*|X| by positivity),
      mul_le_mul_of_nonneg_left hp hr0.le]
  have hb : |X| * |h| ≤ |X| * r^2+4*r^3 := by
    apply le_of_mul_le_mul_right _ hD
    have ha : |h*D| ≤ |h*D-r^2*W| + r^2*D := by
      calc
        _ = |(h*D-r^2*W)+r^2*W| := by rw [sub_add_cancel]
        _ ≤ _ := by
          apply (abs_add_le _ _).trans
          rw [abs_mul (r^2),abs_of_nonneg (sq_nonneg r)]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (sq_nonneg r))
    rw [abs_mul h D,abs_of_pos hD] at ha
    linarith only [h2,mul_le_mul_of_nonneg_left ha (abs_nonneg X)]
  refine ⟨?_,hb⟩
  by_contra! big
  have h25 : r^2 ≤ r^5 := pow_le_pow_right₀ hr (by decide)
  have hd : |X| ≤ D := by
    have : 2*r^2*|X| ≤ 2*r^2*D := by
      exact le_trans (mul_le_mul (by linarith : 2*r^2 ≤ |X|) hy hx0.le hx0.le) hp
    exact le_of_mul_le_mul_left this (by positivity)
  have h3 : 2*|h| ≤ 3*r^2 := by
    apply le_of_mul_le_mul_left _ hx0
    linarith only [hb, mul_le_mul_of_nonneg_right (show 8*r ≤ |X| by
      linarith [show r ≤ r^5 by simpa using pow_le_pow_right₀ hr (show 1 ≤ 5 by decide)])
      (sq_nonneg r)]
  have ht := norm_bound (A:=h) hD hw hn (ho.pow (n:=2))
  rw [abs_of_nonneg (sq_nonneg r)] at ht
  have hv : D ≤ 5*r^2*|h*D-r^2*W| + 3*r^4 := by
    linarith only [ht,mul_le_mul_of_nonneg_right h3 (abs_nonneg (h*D-r^2*W))]
  have h4 : |X| * D ≤ 23*r^5*D := by
    linarith only [mul_le_mul_of_nonneg_left hv hx0.le,
      mul_le_mul_of_nonneg_left h2 (sq_nonneg r),
      mul_le_mul_of_nonneg_left hd (show 0 ≤ r^4 by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (show 4 ≤ 5 by decide)) hD.le]
  have := le_of_mul_le_mul_right h4 hD
  linarith [show 0 < r^5 by positivity]

/-- Integer version of the two successive approximation bounds. X,Y are signed. -/
theorem gap {D W r h X Y e : ℤ}
    (hD : 0 < D) (hw : |W| ≤ D) (hn : |2*W^2-D^2| ≤ 3*D)
    (hr : 1 ≤ r) (ho : Odd r) (he : |e| = 1) (hx : 1 ≤ |X|) (hy : |X| ≤ |Y|)
    (hp : |X| * |Y| ≤ 2*r^2*D) (h1 : h*D = r^2*W+r*(X+Y))
    (h2 : 2*(X*Y+h) = r^2*(e*D-3+e*W)) :
    D < 2^18*r^18 := by
  have hr0 : 0 < r := by omega
  have hx0 : 0 < |X| := by omega
  obtain ⟨hb,hc⟩ := reduce_small hD hw hn hr ho hx hy hp h1
  let A := 2*X*h-e*r^3
  let B := r^2*(e*r+2*X)
  have heo : Odd e := by
    rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp he with h'|h' <;> rw [h'] <;> decide
  have hbo : Odd B := (ho.pow (n:=2)).mul ((heo.mul ho).add_even (even_two_mul X))
  have heq : A*D-B*W = r*(2*X^2-3*r^2-2*h) := by
    dsimp [A,B]
    linear_combination 2*X*h1 + r*h2
  have h37 : r^3 ≤ r^7 := pow_le_pow_right₀ hr (by decide)
  have hA : |A| ≤ 57*r^7 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_mul,he,abs_of_pos (show (0:ℤ)<2 by decide),
      abs_of_pos (show 0 < r^3 by positivity)]
    linarith only [hc,mul_le_mul_of_nonneg_right hb (sq_nonneg r), h37]
  have hB : |B| ≤ 49*r^7 := by
    dsimp [B]
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg r)).trans
    rw [abs_mul,abs_mul,he,abs_of_pos hr0,abs_of_pos (show (0:ℤ)<2 by decide)]
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg r), h37]
  have hh : |h| ≤ 5*r^3 := by
    apply le_of_mul_le_mul_left _ hx0
    have hl : r^2 ≤ r^3 := pow_le_pow_right₀ hr (by decide)
    linarith only [hc,mul_le_mul_of_nonneg_left hl hx0.le,
      mul_le_mul_of_nonneg_right hx (show 0 ≤ r^3 by positivity)]
  have hC : |A*D-B*W| ≤ 1165*r^11 := by
    rw [heq,abs_mul,abs_of_pos hr0]
    have hs := abs_sub (2*X^2-3*r^2) (2*h)
    have ht := abs_sub (2*X^2) (3*r^2)
    rw [abs_mul,abs_of_pos (show (0:ℤ)<2 by decide)] at hs
    rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ 2*X^2),
      abs_of_nonneg (by positivity : (0:ℤ) ≤ 3*r^2)] at ht
    have hsx := pow_le_pow_left₀ (abs_nonneg X) hb 2
    rw [sq_abs] at hsx
    have hu : |2*X^2-3*r^2-2*h| ≤ 1165*r^10 := by
      linarith only [hs,ht,hsx,hh,pow_le_pow_right₀ hr (show 3 ≤ 10 by decide),
        pow_le_pow_right₀ hr (show 2 ≤ 10 by decide)]
    linarith only [mul_le_mul_of_nonneg_left hu hr0.le]
  have hh0 := norm_bound (A:=A) hD hw hn hbo
  have ha : |A| + |B| ≤ 106*r^7 := by linarith
  have ht := mul_le_mul ha hC (abs_nonneg _) (by positivity)
  have hs := pow_le_pow_left₀ (abs_nonneg B) hB 2
  rw [sq_abs] at hs
  norm_num
  linarith only [hh0,ht,hs, pow_le_pow_right₀ hr (show 14 ≤ 18 by decide),
      show 0 < r^18 by positivity]

/-- A split into two signed factors congruent to 1 modulo g. The Pell
    identities supply U and the size estimates in the written proof. -/
theorem signed_factors {D W U r g X Y e Q : ℤ}
    (hD : 0 < D) (hw : |W| ≤ D) (hn : |2*W^2-D^2| ≤ 3*D)
    (hg : 0 < g) (hr : 1 ≤ r) (ho : Odd r) (he : |e| = 1)
    (hd : D = g*r) (hx : 1 ≤ |X|) (hy : |X| ≤ |Y|)
    (hp : g^2 * (|X| * |Y|) ≤ 2*D^3)
    (hu : 2*U = e*D-3+e*W)
    (hq : e*Q = 1+D*(D*U-W)) (hf : e*Q = (1+g*X)*(1+g*Y)) :
    g^18 < 2^18*D^17 := by
  have hp' : |X| * |Y| ≤ 2*r^2*D := by
    apply le_of_mul_le_mul_left _ (show 0 < g^2 by positivity)
    rw [hd] at hp ⊢
    linarith only [hp]
  let h := r^2*U-X*Y
  have h1 : h*D = r^2*W+r*(X+Y) := by
    apply mul_left_cancel₀ hg.ne'
    dsimp [h]
    rw [hd] at hq ⊢
    linear_combination r*hf - r*hq
  have h2 : 2*(X*Y+h) = r^2*(e*D-3+e*W) := by
    dsimp [h]
    linear_combination r^2*hu
  have hg0 := gap hD hw hn hr ho he hx hy hp' h1 h2
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ r^18 by positivity)
  rw [← mul_pow, ← hd]
  linarith only [mul_lt_mul_of_pos_right hg0 (show 0 < D^17 by positivity)]

#print axioms pell_parameters
#print axioms norm_bound
#print axioms gap
#print axioms signed_factors

/-- If T (the unsigned order) divides F in every large-ratio case, a
    single comparison at F works when F is prime to n. -/
theorem truncated_test {s r n T F : ℕ}
    (ht : s ∣ T) (hr : r = s ∨ r = n*s)
    (hcap : r = n*s → T ∣ F) (hcop : ¬n ∣ F) :
    r = n*s ↔ T ∣ F ∧ ¬r ∣ F := by
  constructor
  · intro h
    exact ⟨hcap h, fun d => hcop (dvd_trans (dvd_mul_right n s) (h ▸ d))⟩
  · rintro ⟨hd,ha⟩
    exact hr.resolve_left (fun h => ha (h.symm ▸ ht.trans hd))

/-- The same criterion after stripping redundant copies of n from F.
    Here a is the last multiple of T reached by successive divisions. -/
theorem after_descent {s r n T a : ℕ} (hn2 : Nat.Coprime n 2)
    (ht : s ∣ T) (ht2 : T ∣ 2*s) (hr : r = s ∨ r = n*s)
    (ha : T ∣ a) (hstop : ¬n*T ∣ a) :
    r = n*s ↔ ¬r ∣ a := by
  constructor
  · intro he hd
    have htt : n*T ∣ 2*a := by
      have h0 : n*T ∣ 2*(n*s) := by
        rw [show 2*(n*s) = n*(2*s) by ring]
        exact Nat.mul_dvd_mul_left n ht2
      exact h0.trans (Nat.mul_dvd_mul_left 2 (he ▸ hd))
    obtain ⟨j,hj⟩ := ha
    rw [Nat.mul_comm n T,hj,show 2*(T*j)=T*(2*j) by ring] at htt
    have hT : 0 < T := by
      by_contra! h
      have ha0 : a = 0 := by rw [hj,show T = 0 by omega,zero_mul]
      exact hstop (ha0 ▸ dvd_zero _)
    have hdj := hn2.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hT htt)
    exact hstop (by rw [hj,Nat.mul_comm n T]; exact Nat.mul_dvd_mul_left _ hdj)
  · intro h
    exact hr.resolve_left (fun he => h (he.symm ▸ ht.trans ha))

#print axioms truncated_test
#print axioms after_descent

end LeftToSolveLab.LargeLocal
