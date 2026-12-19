import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic

/- A size obstruction for prime powers in a passing split return time. -/
namespace LeftToSolveLab.SplitPeriods

def coeff : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => ((coeff n).1 + 2*(coeff n).2, (coeff n).1 + (coeff n).2)

abbrev A (n : ℕ) := (coeff n).1
abbrev P (n : ℕ) := (coeff n).2

private theorem norm (n : ℕ) :
    (A n : ℤ)^2 - 2*(P n : ℤ)^2 = (-1:ℤ)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((↑(A n + 2*P n):ℤ))^2 - 2*(↑(A n + P n):ℤ)^2 = _
    push_cast
    rw [pow_succ]
    linear_combination -ih

private theorem odd_norm {n : ℕ} (h : Odd n) : 2*P n^2 = A n^2+1 := by
  have e := norm n
  rw [h.neg_one_pow] at e
  have hz : 2*(P n:ℤ)^2 = (A n:ℤ)^2+1 := by linarith
  exact_mod_cast hz

private theorem add (i j : ℕ) :
    A (i+j) = A i*A j+2*P i*P j ∧ P (i+j) = A i*P j+P i*A j := by
  induction j with
  | zero => simp [A,P,coeff]
  | succ j ih =>
    change A (i+j)+2*P (i+j) =
        A i*(A j+2*P j) + 2*P i*(A j+P j) ∧
      A (i+j)+P (i+j) =
        A i*(A j+P j) + P i*(A j+2*P j)
    rw [ih.1,ih.2]
    constructor <;> ring

private theorem leA (n : ℕ) : P n ≤ A n := by
  cases n with
  | zero => decide
  | succ n => change A n + P n ≤ A n + 2*P n; omega

private theorem monoA : Monotone A := by
  apply monotone_nat_of_le_succ
  intro n
  change A n ≤ A n+2*P n
  omega

private theorem monoP : Monotone P := by
  apply monotone_nat_of_le_succ
  intro n
  change P n ≤ A n+P n
  omega

private theorem triple {u : ℕ} (h : Odd u) :
    A (3*u) = A u * (4*A u^2+3) := by
  rw [show 3*u = u+u+u by omega, (add _ _).1, (add u u).1, (add u u).2]
  linear_combination (3*A u) * (odd_norm h)

private theorem adjacent {k j : ℕ} (ho : Odd k) (hj : j = k+1 ∨ j+1 = k) :
    P (k+j) = 1 + 2*A k*P j ∧ (A k).Coprime (P j) := by
  have h : 2*P k^2 = A k^2+1 := odd_norm ho
  have h1 : P k*A j = A k*P j+1 := by
    rcases hj with hj|hj
    · subst j
      change P k*(A k+2*P k) = A k*(A k+P k)+1
      nlinarith
    · have he : Even j := by obtain ⟨a,ha⟩ := ho; exact ⟨j/2,by omega⟩
      subst k
      have hh := norm j
      rw [he.neg_one_pow] at hh
      have h2 : A j^2 = 2*P j^2+1 := by
        exact_mod_cast (show (A j:ℤ)^2 = 2*(P j:ℤ)^2+1 by linarith)
      change (A j + P j)*A j = (A j+2*P j)*P j+1
      nlinarith
  constructor
  · rw [(add _ _).2,h1]; ring
  · let g := Nat.gcd (A k) (P j)
    have ha : g ∣ A k := Nat.gcd_dvd_left _ _
    have hp : g ∣ P j := Nat.gcd_dvd_right _ _
    have hd : g ∣ P k := by
      rcases hj with hj|hj
      · subst j
        change g ∣ A k + P k at hp
        exact (Nat.dvd_add_right ha).mp hp
      · subst k
        change g ∣ A j + 2*P j at ha
        change g ∣ A j + P j
        exact dvd_add ((Nat.dvd_add_left (dvd_mul_of_dvd_right hp 2)).mp ha) hp
    have ht : g ∣ A k^2+1 := h ▸ dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) 2
    exact Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_pow ha (by decide : 2 ≠ 0))).mp ht)

private theorem separate {p a b c : ℕ} (hp : p.Prime) (h : a.Coprime b)
    (hd : p^c ∣ a*b) : p^c ∣ a ∨ p^c ∣ b := by
  by_cases hpb : p ∣ b
  · have hh : p.Coprime a := h.symm.coprime_dvd_left hpb
    exact Or.inr ((hh.pow_left c).dvd_of_dvd_mul_left hd)
  · have hh := hp.coprime_iff_not_dvd.mpr hpb
    exact Or.inl ((hh.pow_left c).dvd_of_dvd_mul_right hd)

private theorem prime_to_three {u : ℕ} (hu : Odd u) : ¬3 ∣ A u := by
  intro h
  have h1 : (2:ZMod 3)*(P u : ZMod 3)^2 = (A u:ZMod 3)^2+1 := by
    exact_mod_cast congrArg (fun x : ℕ => (x : ZMod 3)) (odd_norm hu)
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr h] at h1
  exact (by decide : ∀ x : ZMod 3, 2*x^2 ≠ 0^2+1) _ h1

private theorem triple_coprime {u : ℕ} (hu : Odd u) :
    (A u).Coprime (4*A u^2+3) := by
  apply Nat.coprime_of_dvd'
  intro p hp h1 h2
  have h3 : p ∣ 3 :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow h1 (by decide : 2 ≠ 0)) 4)).mp h2
  have eq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3
  exact (prime_to_three hu (eq ▸ h1)).elim

private theorem double_coprime (l : ℕ) : (2*P l).Coprime (A l) := by
  apply Nat.coprime_of_dvd'
  intro p hp h1 h2
  have h3 : (p:ℤ) ∣ 2*(P l : ℤ)^2 := by
    rw [sq,← mul_assoc]
    exact dvd_mul_of_dvd_left (by exact_mod_cast h1) _
  have h4 : (p:ℤ) ∣ (A l : ℤ)^2 :=
    dvd_pow (by exact_mod_cast h2) (by decide : 2 ≠ 0)
  have ht := dvd_sub h4 h3
  rw [norm] at ht
  have hv := Int.natAbs_dvd_natAbs.mpr ht
  simpa using hv

private theorem positive (n : ℕ) : 0 < A n := by
  exact lt_of_lt_of_le (by decide : 0 < A 0) (monoA (Nat.zero_le n))

private theorem cube {u k j : ℕ} (hu : Odd u) (hu3 : 3 ≤ u) (hk : k = 3*u)
    (hj : j = k+1 ∨ j+1 = k) :
    (4*A u^2+3)^3 < 8*P (k+j) := by
  have ho : Odd k := hk.symm ▸ Odd.mul (by decide : Odd 3) hu
  have ha : 7 ≤ A u := monoA hu3
  have hak : 7 ≤ A k := monoA (by omega : 3 ≤ k)
  have hr : 7*P k ≤ 5*A k := by
    have hn := odd_norm ho
    by_contra! h
    have h2 := Nat.pow_le_pow_left h (2:ℕ)
    nlinarith
  have hn := odd_norm ho
  have hs : 7 * P (k+k-1) ≥ 4*A k^2 := by
    have hh : P (k+k-1)+P (k+k) = A (k+k) := by
      have hsucc (n : ℕ) : P n+P (n+1) = A (n+1) := by
        change P n + (A n+P n) = A n+2*P n
        omega
      have hh := hsucc (k+k-1)
      rwa [show k+k-1+1=k+k by omega] at hh
    rw [(add _ _).1, (add _ _).2] at hh
    nlinarith [Nat.mul_le_mul_left (2*A k) hr]
  have hm := monoP (show k+k-1 ≤ k+j by omega)
  rw [show A k = A u*(4*A u^2+3) by rw [hk, triple hu]] at hs
  have ht : 7*(4*A u^2+3) < 32*A u^2 := by nlinarith
  have hv := Nat.mul_lt_mul_of_pos_right ht
    (show 0 < (4*A u^2+3)^2 by positivity)
  nlinarith only [hs,hm,hv]

theorem split_bound {k j u l p c r : ℕ} (hu : Odd u) (hu3 : 3 ≤ u)
    (hk : k = 3*u) (hj : j = k+1 ∨ j+1 = k) (hl : j = l+l)
    (hp : p.Prime) (hd : p^c ∣ r) (hr : 2*r ∣ P (k+j)-1) :
    p^c ≤ 4*A u^2+3 ∧ (p^c)^3 < 8*P (k+j) := by
  have ho : Odd k := hk.symm ▸ Odd.mul (by decide : Odd 3) hu
  obtain ⟨hv,hg⟩ := adjacent ho hj
  rw [hv, Nat.add_sub_cancel_left, mul_assoc] at hr
  have hx := hd.trans (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hr)
  have hle : p^c ≤ 4*A u^2+3 := by
    rcases separate hp hg hx with h|h
    · rw [hk, triple hu] at h
      rcases separate hp (triple_coprime hu) h with h|h
      · have hb := Nat.le_of_dvd (positive u) h
        nlinarith
      · exact Nat.le_of_dvd (by positivity) h
    · have h2 : A (u+u) = 2*A u^2+1 := by
        rw [(add _ _).1]
        nlinarith [odd_norm hu]
      have hb := monoA (show l ≤ u+u by omega)
      rw [h2] at hb
      rw [hl,(add _ _).2,show A l*P l+P l*A l=2*P l*A l by ring] at h
      rcases separate hp (double_coprime l) h with h|h
      · have hpos : 0 < P l := lt_of_lt_of_le (by decide : 0 < P 1) (monoP (by omega))
        have hh := Nat.le_of_dvd (by positivity) h
        have := leA l
        omega
      · exact le_trans (Nat.le_of_dvd (positive _) h) (by omega)
  exact ⟨hle,lt_of_le_of_lt (Nat.pow_le_pow_left hle 3) (cube hu hu3 hk hj)⟩

/-- Apply to the image x of w modulo the subgroup generated by beta. -/
theorem no_split_lift {G : Type*} [Monoid G] {x : G}
    {k j u l p c e : ℕ} (hu : Odd u) (hu3 : 3 ≤ u)
    (hk : k = 3*u) (hj : j = k+1 ∨ j+1 = k) (hl : j = l+l)
    (hp : p.Prime) (hd : p^c ∣ orderOf x)
    (he : P (k+j) = 1+2*(k+j)*e) (hlarge : 8*P (k+j) ≤ (p^c)^3) :
    x^e ≠ 1 := by
  intro hx
  have hr : 2*orderOf x ∣ P (k+j)-1 := by
    rw [he,Nat.add_sub_cancel_left,mul_assoc]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right (orderOf_dvd_of_pow_eq_one hx) _)
  exact (Nat.not_lt_of_ge hlarge) (split_bound hu hu3 hk hj hl hp hd hr).2

#print axioms split_bound
#print axioms no_split_lift

end LeftToSolveLab.SplitPeriods
