import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/- Arithmetic part of the norm-7 argument. Higher reciprocity (which supplies
   the sum of local characters) is proved separately in norm-seven.md. -/
namespace LeftToSolveLab.NormSeven

/-- The Pell ratio and a primitive sixth root can coincide only above 7. -/
theorem common_root {K : Type*} [Field K] {d : K}
    (hp : d^2 + 6*d + 1 = 0) (hc : d^2 - d + 1 = 0) : (7 : K) = 0 := by
  have hd : d ≠ 0 := by
    rintro rfl
    norm_num at hc
  apply (mul_eq_zero.mp (show 7*d = 0 by linear_combination hp - hc)).resolve_right hd

/-- Retain the first-order term in the signed prime factorization. -/
theorem first_order (p : ℤ) (l : List ℤ) :
    ∃ t : ℤ, (l.map (fun x => 1+p*x)).prod = 1+p*(l.sum+p*t) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x l ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t+x*(l.sum+p*t), ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ht]
    ring

theorem sum_reduction {n : ℕ} {a b : ℤ} {l : List ℤ}
    (hp : (n : ℤ)*a ≠ 0)
    (hprod : (l.map (fun x => 1+(n : ℤ)*a*x)).prod = 1+(n : ℤ)*a*b) :
    (l.sum : ZMod n) = (b : ZMod n) := by
  obtain ⟨t, ht⟩ := first_order ((n : ℤ)*a) l
  rw [hprod] at ht
  have he := mul_left_cancel₀ hp (add_left_cancel ht)
  have hh := congrArg (fun z : ℤ => (z : ZMod n)) he
  simpa using hh.symm

/-- If w^M and w^R are powers of an element of order n, the two
    exponents satisfy the cross-multiplied equality in ZMod n. -/
theorem local_relation {n M R c j : ℕ} {G : Type*} [Group G] {w d : G}
    (hd : orderOf d = n) (hc : w^M = d^c) (hj : w^R = d^j) :
    (c : ZMod n) * R = (j : ZMod n) * M := by
  have h : d^(c*R) = d^(j*M) := by
    rw [pow_mul, pow_mul, ← hc, ← hj, ← pow_mul, ← pow_mul, Nat.mul_comm M]
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, ← hd]
  exact (pow_eq_pow_iff_modEq).mp h

/-- Each row records a signed quotient and signed local character. For an
    arbitrary return use a = 1, B = ε·2e, R = 2 times the return. -/
theorem weighted {n : ℕ} (rows : List (ℤ × ZMod n))
    {a R B : ℤ} {C J : ZMod n}
    (hp : (n : ℤ)*a ≠ 0)
    (hprod : ((rows.map Prod.fst).map (fun x => 1+(n : ℤ)*a*x)).prod =
        1+(n : ℤ)*a*B)
    (hlocal : ∀ u ∈ rows, u.2 * (R : ZMod n) = J * (u.1 : ZMod n))
    (hsymbol : (rows.map Prod.snd).sum = C) :
    C * (R : ZMod n) = J * (B : ZMod n) := by
  have linear (l : List (ℤ × ZMod n))
      (h : ∀ u ∈ l, u.2 * (R : ZMod n) = J * (u.1 : ZMod n)) :
      (l.map Prod.snd).sum * (R : ZMod n) = J * ((l.map Prod.fst).sum : ZMod n) := by
    induction l with
    | nil => simp
    | cons u l ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, mul_add]
      rw [h u (by simp), ih (fun v hv => h v (by simp [hv]))]
  rw [← hsymbol, linear rows hlocal, sum_reduction hp hprod]

/-- Given the coefficient relation in (1), every return to ±<d> has the
    predicted exponent. The same sign is retained on the two sides. -/
theorem return_unit {n : ℕ} [Fact n.Prime] {G : Type*} [CommGroup G]
    {w d sign : G} {a h b : ℕ} {j e : ZMod n}
    (hd : orderOf d = n) (he : e ≠ 0) (hb : (b : ZMod n)*e = j)
    (hr : w^a = sign * d^h)
    (hphase : (h : ZMod n)*e = (a : ZMod n)*j) :
    (w / d^b)^a = sign := by
  have eq : (h : ZMod n) = ((b*a : ℕ) : ZMod n) := by
    apply mul_right_cancel₀ he
    rw [hphase, ← hb, Nat.cast_mul]
    ring
  rw [ZMod.natCast_eq_natCast_iff, ← hd] at eq
  have heq : d^h = d^(b*a) := pow_eq_pow_iff_modEq.mpr eq
  rw [div_pow, hr, heq, pow_mul, mul_div_cancel_right]

/-- Cancel only when R is a unit. This includes the descent with
    a = n^(s-1) and L the number by which the initial exponent was divided. -/
theorem predicted_sum {n : ℕ} [Fact n.Prime] (rows : List (ℤ × ZMod n))
    {a R L ε : ℤ} {C J : ZMod n}
    (hp : (n : ℤ)*a ≠ 0) (hR : (R : ZMod n) ≠ 0)
    (hprod : ((rows.map Prod.fst).map (fun x => 1+(n : ℤ)*a*x)).prod =
        1+(n : ℤ)*a*(ε*L*R))
    (hlocal : ∀ u ∈ rows, u.2 * (R : ZMod n) = J * (u.1 : ZMod n))
    (hsymbol : (rows.map Prod.snd).sum = C) :
    C = J * (ε : ZMod n) * (L : ZMod n) := by
  apply mul_right_cancel₀ hR
  rw [weighted rows hp hprod hlocal hsymbol]
  push_cast
  ring

/-- One incompatible prime forces every return exponent R to vanish mod n.
    B is the signed global quotient, not the return exponent. -/
theorem incompatible {n : ℕ} [Fact n.Prime] (rows : List (ℤ × ZMod n))
    {R B : ℤ} {C J : ZMod n} {u : ℤ × ZMod n}
    (hprod : ((rows.map Prod.fst).map (fun x => 1+(n : ℤ)*1*x)).prod =
        1+(n : ℤ)*1*B)
    (hlocal : ∀ v ∈ rows, v.2 * (R : ZMod n) = J * (v.1 : ZMod n))
    (hsymbol : (rows.map Prod.snd).sum = C) (hu : u ∈ rows)
    (hbad : u.2 * (B : ZMod n) ≠ C * u.1) :
    (R : ZMod n) = 0 := by
  have hp : (n : ℤ)*1 ≠ 0 := by
    have hn := (Fact.out : n.Prime).ne_zero
    simp [hn]
  have eq := weighted rows hp hprod hlocal hsymbol
  by_contra hne
  apply hbad
  apply mul_right_cancel₀ hne
  calc
    _ = (u.2 * (R : ZMod n)) * B := by ring
    _ = (C * (R : ZMod n)) * u.1 := by rw [hlocal u hu, eq]; ring
    _ = _ := by ring

#print axioms common_root
#print axioms local_relation
#print axioms weighted
#print axioms return_unit
#print axioms predicted_sum
#print axioms incompatible
end LeftToSolveLab.NormSeven
