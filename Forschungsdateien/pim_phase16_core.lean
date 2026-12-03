import Std

namespace PIM

/-- Quotient and remainder are forced by a positive divisor and a bounded remainder. -/
theorem division_unique {word divisor quotient remainder : Nat}
    (positive : 0 < divisor) (small : remainder < divisor)
    (equation : word = divisor * quotient + remainder) :
    quotient = word / divisor ∧ remainder = word % divisor := by
  constructor
  · rw [equation, Nat.add_comm, Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt small]
    simp
  · rw [equation, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

/-- An inverse written with both representatives in the positive residue system is unique. -/
theorem inverse_unique {a d b c k l : Nat}
    (hb : 1 ≤ b ∧ b ≤ d) (hc : 1 ≤ c ∧ c ≤ d)
    (hbk : a * b = 1 + k * d) (hcl : a * c = 1 + l * d) :
    b = c ∧ k = l := by
  have hd : 0 < d := by omega
  have cross : c + d * (k * c) = b + d * (l * b) := by
    calc
      _ = (1 + k * d) * c := by grind
      _ = (a * b) * c := by rw [hbk]
      _ = (a * c) * b := by grind
      _ = (1 + l * d) * b := by rw [hcl]
      _ = _ := by grind
  have difference : c - 1 + d * (k * c) = b - 1 + d * (l * b) := by omega
  have congruence := congrArg (fun x : Nat => x % d) difference
  simp only [Nat.add_mul_mod_self_left] at congruence
  have hb' : b - 1 < d := by omega
  have hc' : c - 1 < d := by omega
  rw [Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hc'] at congruence
  have hbc : b = c := by omega
  refine ⟨hbc, Nat.mul_right_cancel hd ?_⟩
  rw [hbc, hcl] at hbk
  omega

theorem inverse_implies_coprime {a d b k : Nat}
    (equation : a * b = 1 + k * d) : a.gcd d = 1 := by
  have left : a.gcd d ∣ a * b := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left a d) b
  have right : a.gcd d ∣ k * d := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right a d) k
  apply Nat.dvd_one.mp
  exact (Nat.dvd_add_iff_left right).2 (equation ▸ left)

private theorem bezout (a d : Nat) :
    ∃ u v : Int, (a.gcd d : Int) = (a : Int) * u + (d : Int) * v := by
  by_cases hd : d = 0
  · subst d
    exact ⟨1, 0, by simp⟩
  · obtain ⟨u, v, huv⟩ := bezout d (a % d)
    have castDivision : (d : Int) * ((a / d : Nat) : Int) +
        ((a % d : Nat) : Int) = (a : Int) := by
      have e := congrArg Int.ofNat (Nat.div_add_mod a d)
      change ((d * (a / d) + a % d : Nat) : Int) = (a : Int) at e
      simpa only [Int.natCast_add, Int.natCast_mul] using e
    have castRemainder :
        ((a % d : Nat) : Int) = (a : Int) - (d : Int) * ((a / d : Nat) : Int) := by
      omega
    have gcdStep : a.gcd d = d.gcd (a % d) := by
      rw [Nat.gcd_comm a d, Nat.gcd_rec d a, Nat.gcd_comm (a % d) d]
    refine ⟨v, u - ((a / d : Nat) : Int) * v, ?_⟩
    rw [gcdStep, huv, castRemainder]
    grind
termination_by d
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero hd)

theorem coprime_gives_inverse {a d : Nat} (ha : 0 < a) (hd : 0 < d)
    (hc : a.gcd d = 1) :
    ∃ b k : Nat, 1 ≤ b ∧ b ≤ d ∧ a * b = 1 + k * d := by
  obtain ⟨u, v, huv⟩ := bezout a d
  simp only [hc, Int.natCast_one] at huv
  have hdInt : 0 < (d : Int) := by omega
  let t : Int := (u - 1) % (d : Int) + 1
  have htModLo : 0 ≤ (u - 1) % (d : Int) :=
    Int.emod_nonneg _ (by omega)
  have htModHi : (u - 1) % (d : Int) < (d : Int) := Int.emod_lt_of_pos _ hdInt
  have ht : 1 ≤ t ∧ t ≤ (d : Int) := by
    dsimp [t]
    omega
  have tCast : (t.toNat : Int) = t := Int.toNat_of_nonneg (by omega)
  have tEq : t = u - (d : Int) * ((u - 1) / (d : Int)) := by
    have e := Int.mul_ediv_add_emod (u - 1) (d : Int)
    dsimp [t]
    omega
  let k : Int := -(v + (a : Int) * ((u - 1) / (d : Int)))
  have ab : (a : Int) * t = 1 + k * (d : Int) := by
    dsimp [k]
    rw [tEq]
    grind
  have htpos : 0 < t := by omega
  have hprod : 0 < (a : Int) * t := Int.mul_pos (by omega) htpos
  have hk : 0 ≤ k := by
    by_cases h : 0 ≤ k
    · exact h
    · have h' : k < 0 := by omega
      have : k * (d : Int) < 0 := Int.mul_neg_of_neg_of_pos h' hdInt
      omega
  refine ⟨t.toNat, k.toNat, by omega, by omega, ?_⟩
  have kCast : (k.toNat : Int) = k := Int.toNat_of_nonneg hk
  have e : ((a * t.toNat : Nat) : Int) = ((1 + k.toNat * d : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, tCast, kCast]
    exact ab
  omega

structure Query where
  limit : Nat
  scale : Nat
  modulus : Nat
  vLower : Nat
  vUpper : Nat
  mLower : Nat
  mUpper : Nat
  angleResidue : Nat
  vResidue : Nat
  mResidue : Nat

structure Point where
  d : Nat
  v : Nat
  a : Nat

structure Evidence where
  m : Nat
  b : Nat
  k : Nat
  R : Nat
  U : Nat
  QR : Nat
  QV : Nat
  QM : Nat

structure Region (q : Query) (p : Point) (m : Nat) : Prop where
  dPositive : 0 < p.d
  vAtLeastTwo : 2 ≤ p.v
  aPositive : 0 < p.a
  aBound : p.a ≤ p.d
  mBound : m ≤ q.limit
  vLower : q.vLower ≤ p.v
  vUpper : p.v ≤ q.vUpper
  mLower : q.mLower ≤ m
  mUpper : m ≤ q.mUpper

structure ValidResidues (q : Query) : Prop where
  modulusPositive : 0 < q.modulus
  angleSmall : q.angleResidue < q.modulus
  vSmall : q.vResidue < q.modulus
  mSmall : q.mResidue < q.modulus

structure Admitted (q : Query) (p : Point) : Prop where
  region : Region q p (p.d * p.v)
  coprime : p.a.gcd p.d = 1
  angleResidue : ((q.scale * p.a) / p.d) % q.modulus = q.angleResidue
  vResidue : p.v % q.modulus = q.vResidue
  mResidue : (p.d * p.v) % q.modulus = q.mResidue

structure Satisfies (q : Query) (p : Point) (e : Evidence) : Prop where
  region : Region q p e.m
  product : p.d * p.v = e.m
  bLower : 1 ≤ e.b
  bUpper : e.b ≤ p.d
  inverse : p.a * e.b = 1 + e.k * p.d
  angleBound : e.U < p.d
  angle : q.scale * p.a = p.d * e.R + e.U
  angleResidue : e.R = q.modulus * e.QR + q.angleResidue
  vResidue : p.v = q.modulus * e.QV + q.vResidue
  mResidue : e.m = q.modulus * e.QM + q.mResidue

theorem satisfies_implies_admitted {q : Query} {p : Point} {e : Evidence}
    (hq : ValidResidues q) (h : Satisfies q p e) : Admitted q p := by
  have hr := division_unique h.region.dPositive h.angleBound h.angle
  have ha := (division_unique hq.modulusPositive hq.angleSmall h.angleResidue).2
  have hv := (division_unique hq.modulusPositive hq.vSmall h.vResidue).2
  have hm := (division_unique hq.modulusPositive hq.mSmall h.mResidue).2
  refine ⟨h.product.symm ▸ h.region, inverse_implies_coprime h.inverse, ?_, hv.symm, ?_⟩
  · simpa only [hr.1] using ha.symm
  · simpa only [← h.product] using hm.symm

theorem admitted_gives_solution {q : Query} {p : Point} (h : Admitted q p) :
    ∃ e : Evidence, Satisfies q p e := by
  obtain ⟨b, k, hlo, hhi, hbk⟩ :=
    coprime_gives_inverse h.region.aPositive h.region.dPositive h.coprime
  let m := p.d * p.v
  let angle := q.scale * p.a
  let R := angle / p.d
  refine ⟨⟨m, b, k, R, angle % p.d, R / q.modulus, p.v / q.modulus, m / q.modulus⟩,
    h.region, rfl, hlo, hhi, hbk, Nat.mod_lt _ h.region.dPositive,
    (Nat.div_add_mod _ _).symm, ?_, ?_, ?_⟩
  · have hrem : R % q.modulus = q.angleResidue := h.angleResidue
    simpa only [hrem] using (Nat.div_add_mod R q.modulus).symm
  · simpa only [h.vResidue] using (Nat.div_add_mod p.v q.modulus).symm
  · change m = q.modulus * (m / q.modulus) + q.mResidue
    have hrem : m % q.modulus = q.mResidue := h.mResidue
    simpa only [hrem] using (Nat.div_add_mod m q.modulus).symm

theorem solution_unique {q : Query} {p : Point} {e f : Evidence}
    (hq : ValidResidues q) (he : Satisfies q p e) (hf : Satisfies q p f) :
    e = f := by
  have hm := he.product.symm.trans hf.product
  obtain ⟨hb, hk⟩ := inverse_unique ⟨he.bLower, he.bUpper⟩ ⟨hf.bLower, hf.bUpper⟩
    he.inverse hf.inverse
  have ea := division_unique he.region.dPositive he.angleBound he.angle
  have fa := division_unique hf.region.dPositive hf.angleBound hf.angle
  have hR := ea.1.trans fa.1.symm
  have hU := ea.2.trans fa.2.symm
  have hQR : e.QR = f.QR := by
    rw [(division_unique hq.modulusPositive hq.angleSmall he.angleResidue).1,
      (division_unique hq.modulusPositive hq.angleSmall hf.angleResidue).1, hR]
  have hQV := (division_unique hq.modulusPositive hq.vSmall he.vResidue).1.trans
    (division_unique hq.modulusPositive hq.vSmall hf.vResidue).1.symm
  have hQM : e.QM = f.QM := by
    rw [(division_unique hq.modulusPositive hq.mSmall he.mResidue).1,
      (division_unique hq.modulusPositive hq.mSmall hf.mResidue).1, hm]
  cases e
  cases f
  simp_all

/-- The fixed-residue system counts each eligible primitive point exactly once. -/
theorem query_bijection (q : Query) (p : Point) (hq : ValidResidues q) :
    Admitted q p ↔ ∃ e, Satisfies q p e ∧ ∀ f, Satisfies q p f → f = e := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := admitted_gives_solution h
    exact ⟨e, he, fun f hf => solution_unique hq hf he⟩
  · rintro ⟨e, he, _⟩
    exact satisfies_implies_admitted hq he

def horner (coefficients : List Int) (x : Int) : Int :=
  match coefficients with
  | [] => 0
  | c :: rest => c + x * horner rest x

/-- The value of a polynomial modulo a modulus depends only on the input residue. -/
theorem horner_residue {x y modulus : Int} (coefficients : List Int)
    (same : x % modulus = y % modulus) :
    horner coefficients x % modulus = horner coefficients y % modulus := by
  induction coefficients with
  | nil => rfl
  | cons c rest ih =>
    change (c + x * horner rest x) % modulus = (c + y * horner rest y) % modulus
    rw [Int.add_emod c (x * horner rest x), Int.add_emod c (y * horner rest y),
      Int.mul_emod x (horner rest x), Int.mul_emod y (horner rest y), same, ih]

theorem centered_horner_residue {x y center modulus : Int} (coefficients : List Int)
    (same : x % modulus = y % modulus) :
    horner coefficients (x - center) % modulus =
      horner coefficients (y - center) % modulus := by
  apply horner_residue
  rw [Int.sub_emod x center, Int.sub_emod y center, same]

/-- Two integers closer than one positive modulus cannot give the same residue. -/
theorem unique_centered_reconstruction {a b modulus : Int}
    (positive : 0 < modulus) (same : a % modulus = b % modulus)
    (lower : -modulus < a - b) (upper : a - b < modulus) :
    a = b := by
  have emod_zero := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp same
  obtain ⟨k, hk⟩ := Int.dvd_iff_emod_eq_zero.mpr emod_zero
  have kzero : k = 0 := by
    by_cases hkpos : 0 < k
    · have hp := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega)
        (Int.le_of_lt positive)
      simp only [Int.mul_one] at hp
      omega
    · by_cases hkneg : k < 0
      · have hn := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega)
          (Int.le_of_lt positive)
        simp only [Int.mul_neg, Int.mul_one] at hn
        omega
      · omega
  simp [kzero] at hk
  omega

/-- A strictly smaller than half-unit error determines the rounded integer uniquely. -/
theorem unique_rounded_integer {encoded denominator a b : Int}
    (positive : 0 < denominator)
    (aLower : -denominator < 2 * (encoded - denominator * a))
    (aUpper : 2 * (encoded - denominator * a) < denominator)
    (bLower : -denominator < 2 * (encoded - denominator * b))
    (bUpper : 2 * (encoded - denominator * b) < denominator) :
    a = b := by
  have hdiff : denominator * (a - b) = denominator * a - denominator * b := by
    exact Int.mul_sub ..
  by_cases hb : a < b
  · have h := Int.mul_le_mul_of_nonneg_left (show a - b ≤ -1 by omega)
      (Int.le_of_lt positive)
    simp only [hdiff, Int.mul_neg, Int.mul_one] at h
    omega
  · by_cases ha : b < a
    · have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a - b by omega)
        (Int.le_of_lt positive)
      simp only [hdiff, Int.mul_one] at h
      omega
    · omega

def packDigits (base : Nat) : List Nat → Nat
  | [] => 0
  | digit :: tail => digit + base * packDigits base tail

/-- Fixed-width packing fits in exactly the claimed number of digit positions. -/
theorem packDigits_lt {base : Nat} (digits : List Nat)
    (bounded : ∀ d ∈ digits, d < base) :
    packDigits base digits < base ^ digits.length := by
  induction digits with
  | nil => simp [packDigits]
  | cons digit digits ih =>
    have hd := bounded digit (by simp)
    have ht := ih fun d hd => bounded d (by simp [hd])
    have step : digit + base * packDigits base digits < base * (packDigits base digits + 1) := by
      rw [Nat.mul_succ]
      omega
    have bound := Nat.mul_le_mul_left base (Nat.succ_le_of_lt ht)
    simpa only [packDigits, List.length_cons, Nat.pow_succ'] using (Nat.lt_of_lt_of_le step bound)

/-- Fixed-width division and remainder extract the original digit at every index. -/
theorem packDigits_get {base : Nat} (positive : 0 < base)
    (digits : List Nat) (bounded : ∀ d ∈ digits, d < base)
    (index : Nat) (inside : index < digits.length) :
    (packDigits base digits / base ^ index) % base = digits.getD index 0 := by
  induction index generalizing digits with
  | zero =>
    cases digits with
    | nil => simp at inside
    | cons digit rest =>
      have hd := bounded digit (by simp)
      simp [packDigits, Nat.mod_eq_of_lt hd]
  | succ index ih =>
    cases digits with
    | nil => simp at inside
    | cons digit rest =>
      have hd := bounded digit (by simp)
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, packDigits,
        Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt hd, Nat.zero_add]
      exact ih rest (fun d h => bounded d (by simp [h])) (by simpa using inside)


end PIM

#print axioms PIM.division_unique
#print axioms PIM.inverse_unique
#print axioms PIM.inverse_implies_coprime
#print axioms PIM.coprime_gives_inverse
#print axioms PIM.query_bijection
#print axioms PIM.centered_horner_residue
#print axioms PIM.unique_centered_reconstruction
#print axioms PIM.unique_rounded_integer
#print axioms PIM.packDigits_lt
#print axioms PIM.packDigits_get

