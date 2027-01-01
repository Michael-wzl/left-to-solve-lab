/- Appended to ExtraNorm.lean by check_extra_norm.py --lean. -/
namespace LeftToSolveLab.ExtraNorm

open Zsqrtd

private def radius (z : GaussianInt) := max |z.re| |z.im|

private theorem rad_star (z : GaussianInt) : radius (star z) = radius z := by
  simp [radius]

private theorem rad_bounds (z : GaussianInt) :
    0 ≤ radius z ∧ z.norm ≤ 2*(radius z)^2 ∧ ∃ x : ℤ, x^2+(radius z)^2 = z.norm := by
  have H : z.norm = z.re^2 + z.im^2 := by rw [norm_def]; ring
  rw [H]
  unfold radius
  rcases le_total |z.re| |z.im| with h | h
  · rw [max_eq_right h, sq_abs]
    exact ⟨abs_nonneg _, by nlinarith [sq_le_sq.mpr h], z.re,rfl⟩
  · rw [max_eq_left h, sq_abs]
    exact ⟨abs_nonneg _, by nlinarith [sq_le_sq.mpr h], z.im, add_comm _ _⟩

private theorem same_radius {z w : GaussianInt} (hn : w.norm = z.norm)
    (hr : radius w = radius z) : z ∣ w ∨ star z ∣ w := by
  have hs : w.re^2+w.im^2 = z.re^2+z.im^2 := by
    rw [norm_def, norm_def] at hn
    linear_combination hn
  have split : (|w.re| = |z.re| ∧ |w.im| = |z.im|) ∨
      (|w.re| = |z.im| ∧ |w.im| = |z.re|) := by
    change max |w.re| |w.im| = max |z.re| |z.im| at hr
    rcases le_total |w.re| |w.im| with hw|hw <;>
      rcases le_total |z.re| |z.im| with hz|hz <;>
      simp only [max_eq_left hw, max_eq_right hw, max_eq_left hz, max_eq_right hz] at hr <;>
      have hq := congrArg (fun a : ℤ => a^2) hr <;>
      simp only [sq_abs] at hq
    · exact Or.inl ⟨(sq_eq_sq_iff_abs_eq_abs _ _).mp (by linarith),hr⟩
    · exact Or.inr ⟨(sq_eq_sq_iff_abs_eq_abs _ _).mp (by linarith),hr⟩
    · exact Or.inr ⟨hr,(sq_eq_sq_iff_abs_eq_abs _ _).mp (by linarith)⟩
    · exact Or.inl ⟨hr,(sq_eq_sq_iff_abs_eq_abs _ _).mp (by linarith)⟩
  simp only [abs_eq_abs] at split
  rcases split with ⟨h|h,j|j⟩|⟨h|h,j|j⟩
  · exact Or.inl (dvd_of_eq (Zsqrtd.ext h j).symm)
  · exact Or.inr (dvd_of_eq (Zsqrtd.ext (by simpa using h) (by simpa using j) :
      w = star z).symm)
  · right; refine ⟨-1, ?_⟩; ext <;> simp [h,j]
  · left; refine ⟨-1, ?_⟩; ext <;> simp [h,j]
  · right; refine ⟨⟨0,1⟩, ?_⟩; ext <;> simp [re_mul,im_mul,h,j]
  · left; refine ⟨⟨0,-1⟩, ?_⟩; ext <;> simp [re_mul,im_mul,h,j]
  · left; refine ⟨⟨0,1⟩, ?_⟩; ext <;> simp [re_mul,im_mul,h,j]
  · right; refine ⟨⟨0,-1⟩, ?_⟩; ext <;> simp [re_mul,im_mul,h,j]

private theorem rad_dvd {z w : GaussianInt} (hn : w.norm = z.norm) (hd : z ∣ w) :
    radius w = radius z := by
  obtain ⟨⟨a,b⟩,rfl⟩ := hd
  by_cases hz : z = 0
  · simp [hz]
  rw [norm_mul] at hn
  have hu := mul_left_cancel₀ (mt GaussianInt.norm_eq_zero.mp hz) (hn.trans (mul_one _).symm)
  change a*a-(-1)*b*b = 1 at hu
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
  obtain ⟨ha1,ha2⟩ := ha
  obtain ⟨hb1,hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> norm_num at hu <;>
    simp [radius, re_mul, im_mul, max_comm]

private theorem rad_both {z t w : GaussianInt} (hc : IsCoprime z.norm t.norm)
    (hn : w.norm = z.norm*t.norm) (hz : z ∣ w) (ht : t ∣ w) :
    radius w = radius (z*t) := by
  have h := hc.map (Int.castRingHom GaussianInt)
  change IsCoprime (z.norm : GaussianInt) (t.norm : GaussianInt) at h
  rw [norm_eq_mul_conj, norm_eq_mul_conj] at h
  have h' := (h.of_isCoprime_of_dvd_left (dvd_mul_right z (star z))).of_isCoprime_of_dvd_right
    (dvd_mul_right t (star t))
  exact rad_dvd (by rw [norm_mul,hn]) (h'.mul_dvd hz ht)

private theorem rad_class {z t w : GaussianInt} (hc : IsCoprime z.norm t.norm)
    (hn : w.norm = z.norm*t.norm) :
    (Misses z w ∨ Misses t w) ↔
    radius w ≠ radius (z*t) ∧ radius w ≠ radius (z*star t) := by
  have h1 := same_radius (z := z*t) (w := w) (by rw [norm_mul,hn])
  have h2 := same_radius (z := z*star t) (w := w) (by rw [norm_mul,norm_conj,hn])
  rw [star_mul] at h1
  rw [star_mul,star_star] at h2
  constructor
  · intro h
    have excl : ∀ {a b : GaussianInt}, (a = z ∨ a = star z) → (b = t ∨ b = star t) →
        ¬ a*b ∣ w := by
      rintro a b ha hb hd
      have da := dvd_trans (dvd_mul_right _ _) hd
      have db := dvd_trans (dvd_mul_left _ _) hd
      rcases h with hx|hx
      · rcases ha with rfl|ha
        · exact hx.1 da
        · exact hx.2 (ha ▸ da)
      · rcases hb with rfl|hb
        · exact hx.1 db
        · exact hx.2 (hb ▸ db)
    constructor
    · intro he
      rcases h1 he with d|d
      · exact excl (.inl rfl) (.inl rfl) d
      · exact excl (.inr rfl) (.inr rfl) (by rwa [mul_comm])
    · intro he
      rcases h2 he with d|d
      · exact excl (.inl rfl) (.inr rfl) d
      · exact excl (.inr rfl) (.inl rfl) (by rwa [mul_comm])
  · rintro ⟨h1',h2'⟩
    by_contra h
    have hz : z ∣ w ∨ star z ∣ w := by unfold Misses at h; tauto
    have ht : t ∣ w ∨ star t ∣ w := by unfold Misses at h; tauto
    rcases hz with dz|dz <;> rcases ht with dt|dt
    · exact h1' (rad_both hc hn dz dt)
    · exact h2' (rad_both (by simpa only [norm_conj] using hc)
        (by simpa only [norm_conj] using hn) dz dt)
    · have h0 := rad_both (z := star z) (t := t) (by simpa only [norm_conj] using hc)
        (by simpa only [norm_conj] using hn) dz dt
      apply h2'
      rw [← rad_star (z*star t), star_mul, star_star, mul_comm t]
      exact h0
    · have h0 := rad_both (z := star z) (t := star t) (by simpa only [norm_conj] using hc)
        (by simpa only [norm_conj] using hn) dz dt
      apply h1'
      rw [← rad_star (z*t), star_mul, mul_comm (star t)]
      exact h0


def width (k : ℕ) := 2 * companion k * pell k
def edge (k : ℕ) := 2 * (pell k)^2

private theorem endpoints {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) :
    let W := width k
    let H := edge k
    1 ≤ H ∧ H < W ∧
    radius (lower k * upper k) = W ∧ radius (lower k * star (upper k)) = H ∧
    (lower k).norm*(upper k).norm = W^2+1 ∧ W^2+1 = H^2+(H-1)^2 := by
  let a := companion k
  let h := pell k
  have he : a^2-2*h^2 = -1 := negative_pell ho
  have hh : 7 ≤ h := by have hs : (k:ℤ) ≤ h := (size k).2; omega
  have ha : 1 ≤ a := (size k).1
  have hlt : h < a := by nlinarith
  have hw : 1 ≤ 2*a*h := by nlinarith
  have ht : 1 ≤ 2*h^2 := by nlinarith
  have prod1 : lower k * upper k = (⟨1,2*a*h⟩ : GaussianInt) := by
    unfold lower upper
    change (⟨h,a-h⟩ : GaussianInt) * ⟨h,a+h⟩ = _
    ext <;> simp [re_mul,im_mul] <;> first | ring1 | linear_combination -he
  have prod2 : lower k * star (upper k) = (⟨a^2,-(2*h^2)⟩ : GaussianInt) := by
    unfold lower upper
    change (⟨h,a-h⟩ : GaussianInt) * star (⟨h,a+h⟩ : GaussianInt) = _
    ext <;> simp [re_mul,im_mul] <;> ring
  dsimp only
  rw [← norm_mul, prod1, prod2]
  refine ⟨ht, show 2*h^2 < 2*a*h by nlinarith, ?_, ?_, ?_, ?_⟩
  · change max |(1:ℤ)| |2*a*h| = 2*a*h
    rw [abs_one, abs_of_pos (by omega : 0 < 2*a*h), max_eq_right hw]
  · change max |a^2| |-(2*h^2)| = 2*h^2
    rw [abs_neg, abs_of_nonneg (sq_nonneg a), abs_of_nonneg (by omega : 0 ≤ 2*h^2),
        max_eq_right (by linarith)]
  · change 1*1-(-1)*(2*a*h)*(2*a*h) = (2*a*h)^2 + 1
    ring
  · change (2*a*h)^2+1 = (2*h^2)^2 + (2*h^2-1)^2
    linear_combination 4*h^2*he

def Interior (k : ℕ) : Prop :=
  ∃ t x : ℤ, 0 < t ∧ t < width k - edge k ∧ x^2 = 1 + t*(2*width k-t)

theorem interior_criterion {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) :
    JointExtra (lower k) (upper k) ↔ Interior k := by
  obtain ⟨hh,hw,r1,r2,hp,hq⟩ := endpoints hk ho
  have hc := cross_coprime ho
  constructor
  · rintro ⟨z,hn,hm⟩
    have hne := (rad_class hc hn).mp hm
    rw [r1, r2] at hne
    obtain ⟨hz,hz',x,hx⟩ := rad_bounds z
    have hlo : edge k ≤ radius z := by
      by_contra! he
      have hs : radius z ≤ edge k-1 := by omega
      nlinarith
    have hhi : radius z ≤ width k := by
      by_contra! he
      nlinarith [sq_nonneg x, show width k + 1 ≤ radius z by omega]
    refine ⟨width k - radius z, x, by omega, by omega, ?_⟩
    linear_combination hx + hn + hp
  · rintro ⟨t,x,ht,ht',hx⟩
    let y := width k - t
    have hy : edge k < y := by dsimp [y]; omega
    have he : x^2+y^2 = width k^2+1 := by
      dsimp [y]
      linear_combination hx
    have hxy : |x| ≤ y := by
      by_contra! h
      nlinarith [sq_abs x, show y+1 ≤ |x| by omega]
    let z : GaussianInt := ⟨x,y⟩
    have hn : z.norm = (lower k).norm*(upper k).norm := by
      rw [hp, ← he]
      change x*x-(-1)*y*y = x^2+y^2
      ring
    have hr : radius z = y := by
      change max |x| |y| = y
      rw [abs_of_pos (by omega : 0 < y), max_eq_right hxy]
    refine ⟨z,hn,(rad_class hc hn).mpr ?_⟩
    rw [r1,r2,hr]
    dsimp [y]
    omega

#print axioms interior_criterion

end LeftToSolveLab.ExtraNorm
