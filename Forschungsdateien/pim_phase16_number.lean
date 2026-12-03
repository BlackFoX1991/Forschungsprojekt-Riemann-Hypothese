import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic

namespace PIM
open Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

private def primitiveSum (n : ℕ) : ℂ :=
  ∑ z ∈ primitiveRoots n ℂ, z

private def standardRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

private theorem standardRoot_isPrimitive {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (standardRoot n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

private theorem allRoots_image {n : ℕ} (hn : 0 < n) :
    nthRootsFinset n (1 : ℂ) = (Finset.range n).image (fun i => standardRoot n ^ i) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  have hroot := standardRoot_isPrimitive hn
  ext z
  rw [Polynomial.mem_nthRootsFinset hn, Finset.mem_image]
  constructor
  · intro hz
    obtain ⟨i, hi, hpow⟩ := hroot.eq_pow_of_pow_eq_one hz
    exact ⟨i, Finset.mem_range.mpr hi, hpow⟩
  · rintro ⟨i, _, rfl⟩
    rw [pow_right_comm, hroot.pow_eq_one, one_pow]

private theorem sum_allRoots {n : ℕ} (hn : 0 < n) :
    ∑ z ∈ nthRootsFinset n (1 : ℂ), z = (1 : ArithmeticFunction ℂ) n := by
  classical
  rw [allRoots_image hn, Finset.sum_image]
  · rw [ArithmeticFunction.one_apply]
    by_cases h : n = 1
    · subst n
      simp
    · rw [if_neg h]
      exact (standardRoot_isPrimitive hn).geom_sum_eq_zero (by omega)
  · exact (standardRoot_isPrimitive hn).injOn_pow

/-- The sum of the primitive complex roots equals the Möbius value. -/
theorem sum_primitive_roots_eq_moebius {n : ℕ} (hn : 0 < n) :
    primitiveSum n = (μ n : ℂ) := by
  classical
  have partition (m : ℕ) (hm : 0 < m) :
      ∑ d ∈ m.divisors, primitiveSum d = (1 : ArithmeticFunction ℂ) m := by
    rw [← sum_allRoots hm, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
      Finset.sum_biUnion]
    · rfl
    · intro a _ b _ hab
      exact IsPrimitiveRoot.disjoint hab
  have inverse := (sum_eq_iff_sum_mul_moebius_eq (f := primitiveSum)
    (g := fun m => (1 : ArithmeticFunction ℂ) m)).mp partition n hn
  have convolution : ((μ : ArithmeticFunction ℂ) * 1) n = primitiveSum n := by
    rw [ArithmeticFunction.mul_apply]
    simpa only [ArithmeticFunction.intCoe_apply] using inverse
  simpa using convolution.symm

private theorem primitiveRoots_image {n : ℕ} (hn : 0 < n) :
    primitiveRoots n ℂ =
      ((Finset.range n).filter fun i => i.Coprime n).image (fun i => standardRoot n ^ i) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  have hroot := standardRoot_isPrimitive hn
  ext z
  simp only [mem_primitiveRoots hn, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hz
    obtain ⟨i, hi, hpow⟩ := hroot.eq_pow_of_pow_eq_one hz.pow_eq_one
    refine ⟨i, ⟨hi, (hroot.pow_iff_coprime hn i).1 ?_⟩, hpow⟩
    rwa [hpow]
  · rintro ⟨i, ⟨_, hcop⟩, rfl⟩
    exact (hroot.pow_iff_coprime hn i).2 hcop

private theorem standardRoot_pow_re (n i : ℕ) :
    (standardRoot n ^ i).re = Real.cos (2 * Real.pi * i / n) := by
  unfold standardRoot
  rw [← Complex.exp_nat_mul]
  have e : ((i : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))) =
      ((2 * Real.pi * (i : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero]

private theorem representative_filter_eq {n : ℕ} (hn : 1 < n) :
    (Finset.range n).filter (fun i => i.Coprime n) =
      (Finset.Icc 1 n).filter (fun i => i.Coprime n) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hi, hcop⟩
    have hiz : i ≠ 0 := by
      rintro rfl
      exact hn.ne' (by simpa [Nat.Coprime] using hcop)
    exact ⟨⟨by omega, by omega⟩, hcop⟩
  · rintro ⟨⟨_, hi⟩, hcop⟩
    have hin : i ≠ n := by
      rintro rfl
      exact hn.ne' (by simpa [Nat.Coprime] using hcop)
    exact ⟨by omega, hcop⟩

/-- Ramanujan's identity for the positive residue system used by ArithNet. -/
theorem ramanujan_cos {n : ℕ} (hn : 0 < n) :
    ∑ a ∈ (Finset.Icc 1 n).filter (fun a => a.Coprime n),
      Real.cos (2 * Real.pi * a / n) = (μ n : ℝ) := by
  classical
  by_cases h : n = 1
  · subst n
    simp
  have hsum := sum_primitive_roots_eq_moebius hn
  rw [primitiveSum, primitiveRoots_image hn, Finset.sum_image] at hsum
  · have re := congrArg Complex.re hsum
    simpa only [Complex.re_sum, standardRoot_pow_re, Complex.intCast_re,
      representative_filter_eq (show 1 < n by omega)] using re
  · intro a ha b hb hab
    exact (standardRoot_isPrimitive hn).injOn_pow
      (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab

/-- The exact unrounded cosine weight for one von Mangoldt value. -/
theorem vonMangoldt_cos (m : ℕ) :
    ArithmeticFunction.vonMangoldt m = ∑ dv ∈ m.divisorsAntidiagonal,
      (∑ a ∈ (Finset.Icc 1 dv.1).filter (fun a => a.Coprime dv.1),
        Real.cos (2 * Real.pi * a / dv.1)) * Real.log (dv.2 : ℝ) := by
  rw [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro dv hdv
  have hd : 0 < dv.1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hdv)
  rw [ramanujan_cos hd]
  simp

/-- The root-exponent inversion cancels every proper prime power. -/
theorem moebius_power_coefficient (exponent : ℕ) :
    (∑ d ∈ exponent.divisors, (μ d : ℚ) / (exponent : ℚ)) =
      if exponent = 1 then 1 else 0 := by
  rw [← Finset.sum_div]
  have h : (∑ d ∈ exponent.divisors, (μ d : ℚ)) =
      (((μ : ArithmeticFunction ℚ) * ζ) exponent) := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    simp only [ArithmeticFunction.intCoe_apply]
  rw [h, ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  split_ifs with he
  · simp [he]
  · simp


theorem normalized_mangoldt_at_prime_power {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ArithmeticFunction.vonMangoldt (p ^ k) / Real.log ((p ^ k : ℕ) : ℝ) = 1 / (k : ℝ) := by
  rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

/-- Errors in a finite approximate sum add up in absolute value. -/
theorem sum_error_bound {α : Type} (points : Finset α) (f g : α → ℝ) (error : ℝ)
    (pointwise : ∀ a ∈ points, |f a - g a| ≤ error) :
    |(∑ a ∈ points, f a) - (∑ a ∈ points, g a)| ≤ (points.card : ℝ) * error := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ a ∈ points, (f a - g a)| ≤ ∑ a ∈ points, |f a - g a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ points, error := Finset.sum_le_sum pointwise
    _ = _ := by simp


private theorem antidiagonal_power_coefficient {k : ℕ} :
    (∑ dj ∈ k.divisorsAntidiagonal,
      ((μ dj.1 : ℚ) / (dj.1 : ℚ)) * (1 / (dj.2 : ℚ))) =
      if k = 1 then 1 else 0 := by
  rw [← moebius_power_coefficient]
  rw [Nat.sum_divisorsAntidiagonal
    (f := fun d j => ((μ d : ℚ) / (d : ℚ)) * (1 / (j : ℚ)))]
  apply Finset.sum_congr rfl
  intro d hd
  have hdiv : d ∣ k := Nat.dvd_of_mem_divisors hd
  have factored : d * (k / d) = k := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hdiv]
  rw [div_mul_div_comm, mul_one, ← Nat.cast_mul, factored]

/-- Finite Möbius inversion for the coefficients indexed by prime-power exponents. -/
theorem finite_power_inversion (bound : ℕ) (hbound : 1 ≤ bound) (f : ℕ → ℚ) :
    (∑ k ∈ Finset.Icc 1 bound, (∑ dj ∈ k.divisorsAntidiagonal,
      ((μ dj.1 : ℚ) / (dj.1 : ℚ)) * (1 / (dj.2 : ℚ))) * f k) = f 1 := by
  have h (k : ℕ) (_hk : k ∈ Finset.Icc 1 bound) :
      (∑ dj ∈ k.divisorsAntidiagonal,
        ((μ dj.1 : ℚ) / (dj.1 : ℚ)) * (1 / (dj.2 : ℚ))) * f k =
        if k = 1 then f k else 0 := by
    rw [antidiagonal_power_coefficient]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h]
  simp [hbound]


end
/-- The divisor-pair regrouping in the inversion of the prime-power sum. -/
theorem truncated_power_inversion (bound : ℕ) (positiveBound : 1 ≤ bound) (f : ℕ → ℚ) :
    (∑ d ∈ Finset.Icc 1 bound, ((μ d : ℚ) / d) *
      (∑ j ∈ Finset.Icc 1 (bound / d), (1 / (j : ℚ)) * f (d * j))) = f 1 := by
  classical
  calc
    _ = ∑ pair ∈ (Finset.Icc 1 bound).sigma (fun d => Finset.Icc 1 (bound / d)),
        ((μ pair.1 : ℚ) / pair.1) * ((1 / (pair.2 : ℚ)) * f (pair.1 * pair.2)) := by
      simp [Finset.sum_sigma', Finset.mul_sum]
    _ = ∑ entry ∈ (Finset.Icc 1 bound).sigma Nat.divisorsAntidiagonal,
        ((μ entry.2.1 : ℚ) / entry.2.1) * ((1 / (entry.2.2 : ℚ)) * f entry.1) := by
      refine Finset.sum_bij (fun pair _ => ⟨pair.1 * pair.2, (pair.1, pair.2)⟩) ?_ ?_ ?_ ?_
      · rintro ⟨d, j⟩ hj
        obtain ⟨hd, hj⟩ := Finset.mem_sigma.mp hj
        obtain ⟨hd, _⟩ := Finset.mem_Icc.mp hd
        obtain ⟨hj, hdiv⟩ := Finset.mem_Icc.mp hj
        have prodPos : 0 < d * j := Nat.mul_pos hd hj
        have prodLe : d * j ≤ bound := by
          rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le hd).mp hdiv
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_Icc.mpr ⟨prodPos, prodLe⟩,
            Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, prodPos.ne'⟩⟩
      · rintro ⟨d, j⟩ _ ⟨d', j'⟩ _ eq
        have components := congrArg (fun entry : Σ _ : ℕ, ℕ × ℕ => entry.2) eq
        have eqd : d = d' := congrArg Prod.fst components
        have eqj : j = j' := congrArg Prod.snd components
        subst d'
        subst j'
        rfl
      · rintro ⟨k, d, j⟩ hk
        obtain ⟨hk, hdj⟩ := Finset.mem_sigma.mp hk
        obtain ⟨_, hk⟩ := Finset.mem_Icc.mp hk
        obtain ⟨heq, hdj⟩ := Nat.mem_divisorsAntidiagonal.mp hdj
        change d * j = k at heq
        change k ≠ 0 at hdj
        subst k
        have hd : 0 < d := by
          by_contra h
          have : d = 0 := by omega
          simp [this] at hdj
        have hj : 0 < j := by
          by_contra h
          have : j = 0 := by omega
          simp [this] at hdj
        have d_le : d ≤ bound :=
          (by simpa using Nat.mul_le_mul_left d hj : d ≤ d * j).trans hk
        have j_le : j ≤ bound / d :=
          (Nat.le_div_iff_mul_le hd).mpr (by simpa only [Nat.mul_comm] using hk)
        exact ⟨⟨d, j⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_Icc.mpr ⟨hd, d_le⟩, Finset.mem_Icc.mpr ⟨hj, j_le⟩⟩, rfl⟩
      · intro _ _
        rfl
    _ = f 1 := by
      simpa only [Finset.sum_sigma', Finset.sum_mul, mul_assoc] using
        finite_power_inversion bound positiveBound f

/-- Rounding by an executable rational floor when the error is strictly below one half. -/
theorem exact_rational_round {value : ℚ} {answer : ℤ}
    (close : |value - (answer : ℚ)| < (1 / 2 : ℚ)) :
    ⌊value + (1 / 2 : ℚ)⌋ = answer := by
  obtain ⟨lo, hi⟩ := abs_lt.mp close
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- The Möbius-weighted inversion preserves a uniform error up to the number of terms. -/
theorem inversion_error_bound (bound : ℕ) (exact approx : ℕ → ℚ)
    (epsilon : ℚ)
    (close : ∀ d ∈ Finset.Icc 1 bound, |approx d - exact d| ≤ epsilon) :
    |(∑ d ∈ Finset.Icc 1 bound, ((μ d : ℚ) / d) * approx d) -
      (∑ d ∈ Finset.Icc 1 bound, ((μ d : ℚ) / d) * exact d)| ≤ bound * epsilon := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 bound, |((μ d : ℚ) / d) * (approx d - exact d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 bound, epsilon := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' : (1 : ℚ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
      have hmu : |(μ d : ℚ)| ≤ (1 : ℚ) := by exact_mod_cast (@abs_moebius_le_one d)
      have hcoef : |(μ d : ℚ) / d| ≤ 1 := by
        rw [abs_div, abs_of_nonneg (by positivity : (0 : ℚ) ≤ d)]
        exact (div_le_one (by positivity : (0 : ℚ) < d)).mpr (hmu.trans hd')
      rw [abs_mul]
      exact (mul_le_mul hcoef (close d hd) (abs_nonneg _) (by norm_num)).trans (by simp)
    _ = _ := by simp [Nat.card_Icc]

/-- Prime-power inversion followed by certified rounding. -/
theorem rounded_power_inversion (bound : ℕ) (positiveBound : 1 ≤ bound)
    (numPowers approx : ℕ → ℚ) (answer : ℤ)
    (exactCount : numPowers 1 = (answer : ℚ)) (epsilon : ℚ)
    (close : ∀ d ∈ Finset.Icc 1 bound, |approx d -
      (∑ j ∈ Finset.Icc 1 (bound / d), (1 / (j : ℚ)) * numPowers (d * j))| ≤ epsilon)
    (budget : (bound : ℚ) * epsilon < (1 / 2 : ℚ)) :
    ⌊(∑ d ∈ Finset.Icc 1 bound, ((μ d : ℚ) / d) * approx d) + (1 / 2 : ℚ)⌋ = answer := by
  have total := inversion_error_bound bound
    (fun d => ∑ j ∈ Finset.Icc 1 (bound / d), (1 / (j : ℚ)) * numPowers (d * j))
    approx epsilon close
  rw [truncated_power_inversion bound positiveBound, exactCount] at total
  exact exact_rational_round (total.trans_lt budget)

/-- Bisection for the first index at which an exact prefix count increases. -/
def firstAbove (score : Nat → Nat) (threshold : Nat) : Nat → Nat → Nat → Nat
  | 0, _, upper => upper
  | fuel + 1, lower, upper =>
    if upper ≤ lower + 1 then upper else
      let middle := lower + (upper - lower) / 2
      if threshold < score middle then firstAbove score threshold fuel lower middle
      else firstAbove score threshold fuel middle upper

theorem firstAbove_spec (score : Nat → Nat) (threshold fuel lower upper : Nat)
    (ordered : lower < upper) (left : score lower ≤ threshold)
    (right : threshold < score upper) (width : upper - lower ≤ 2 ^ fuel) :
    let result := firstAbove score threshold fuel lower upper
    lower < result ∧ result ≤ upper ∧ threshold < score result ∧ score (result - 1) ≤ threshold := by
  induction fuel generalizing lower upper with
  | zero =>
    simp only [Nat.pow_zero] at width
    have prev : upper - 1 = lower := by omega
    simpa only [firstAbove, prev, Nat.le_refl, true_and] using And.intro ordered (And.intro right left)
  | succ fuel ih =>
    by_cases adjacent : upper ≤ lower + 1
    · have prev : upper - 1 = lower := by omega
      simp only [firstAbove, if_pos adjacent, prev, Nat.le_refl, true_and]
      exact ⟨ordered, right, left⟩
    · let middle := lower + (upper - lower) / 2
      have lower_middle : lower < middle := by dsimp [middle]; omega
      have middle_upper : middle < upper := by dsimp [middle]; omega
      have width_left : middle - lower ≤ 2 ^ fuel := by
        rw [pow_succ] at width
        dsimp [middle]
        omega
      have width_right : upper - middle ≤ 2 ^ fuel := by
        rw [pow_succ] at width
        dsimp [middle]
        omega
      simp only [firstAbove, if_neg adjacent]
      change let result := if threshold < score middle
          then firstAbove score threshold fuel lower middle
          else firstAbove score threshold fuel middle upper
        lower < result ∧ result ≤ upper ∧ threshold < score result ∧ score (result - 1) ≤ threshold
      by_cases test : threshold < score middle
      · obtain ⟨lo, hi, inc, prev⟩ := ih lower middle lower_middle left test width_left
        simp only [if_pos test]
        exact ⟨lo, hi.trans middle_upper.le, inc, prev⟩
      · have middle_low : score middle ≤ threshold := by omega
        obtain ⟨lo, hi, inc, prev⟩ := ih middle upper middle_upper middle_low right width_right
        simp only [if_neg test]
        exact ⟨lower_middle.trans lo, hi, inc, prev⟩

/-- A crossing of a monotone prefix count with prime increments is the next prime. -/
theorem firstAbove_is_nextPrime (score : Nat → Nat) (n upper fuel : Nat)
    (mono : Monotone score) (increment : ∀ k, score k < score (k + 1) ↔ (k + 1).Prime)
    (ordered : n < upper) (right : score n < score upper) (width : upper - n ≤ 2 ^ fuel) :
    let p := firstAbove score (score n) fuel n upper
    n < p ∧ p ≤ upper ∧ p.Prime ∧ (∀ q, n < q → q < p → ¬ q.Prime) := by
  let p := firstAbove score (score n) fuel n upper
  obtain ⟨hn, hu, inc, prev⟩ := firstAbove_spec score (score n) fuel n upper ordered le_rfl right width
  change n < p ∧ p ≤ upper ∧ p.Prime ∧ (∀ q, n < q → q < p → ¬ q.Prime)
  have pred : p - 1 + 1 = p := by change n < p at hn; omega
  refine ⟨hn, hu, ?_, ?_⟩
  · have jump : score (p - 1) < score (p - 1 + 1) := by
      rw [pred]
      exact prev.trans_lt inc
    rw [← pred]
    exact (increment (p - 1)).mp jump
  · intro q hq hqp hp
    have qpred : q - 1 + 1 = q := by omega
    have jump : score (q - 1) < score q := by
      rw [← qpred] at hp
      have jump := (increment (q - 1)).mpr hp
      rwa [qpred] at jump
    exact (not_lt_of_ge (prev.trans' (mono (by omega : q ≤ p - 1))))
      ((mono (by omega : n ≤ q - 1)).trans_lt jump)

/-- The successor algorithm given an exact prefix count and sufficient bisection fuel. -/
def nextPrimeFromCount (score : ℕ → ℕ) (n fuel : ℕ) : ℕ :=
  if n < 2 then 2 else firstAbove score (score n) fuel n (2 * n)

theorem nextPrimeFromCount_spec (score : ℕ → ℕ) (n fuel : ℕ)
    (accurate : ∀ x, score x = Nat.primeCounting x) (width : n ≤ 2 ^ fuel) :
    let p := nextPrimeFromCount score n fuel
    n < p ∧ p.Prime ∧ (∀ q, n < q → q < p → ¬ q.Prime) := by
  by_cases small : n < 2
  · simp only [nextPrimeFromCount, if_pos small]
    exact ⟨small, Nat.prime_two, fun _ _ less prime => (not_lt_of_ge prime.two_le) less⟩
  have mono : Monotone score := by
    intro a b h
    simp only [accurate]
    exact Nat.monotone_primeCounting h
  have step (k : ℕ) : score k < score (k + 1) ↔ (k + 1).Prime := by
    simp only [accurate, Nat.primeCounting, Nat.primeCounting']
    exact Nat.count_lt_count_succ_iff
  obtain ⟨q, prime, above, below⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have qpred : q - 1 + 1 = q := by omega
  have jump : score (q - 1) < score q := by
    have eq := step (q - 1)
    rw [qpred] at eq
    exact eq.mpr prime
  have right : score n < score (2 * n) :=
    lt_of_le_of_lt (mono (by omega : n ≤ q - 1)) (jump.trans_le (mono below))
  obtain ⟨above, _, prime, minimal⟩ := firstAbove_is_nextPrime score n (2 * n) fuel
    mono step (by omega) right (by omega)
  simpa only [nextPrimeFromCount, if_neg small] using And.intro above (And.intro prime minimal)

/-- A geometric polynomial for the reciprocal on a bounded interval. -/
theorem reciprocal_geometric_error {baseline value : ℝ}
    (positive : 0 < baseline) (lower : baseline / 8 ≤ value) (upper : value ≤ baseline)
    (terms : ℕ) :
    |((∑ j ∈ Finset.range terms, (1 - value / baseline) ^ j) / baseline) -
      1 / value| ≤ (7 / 8 : ℝ) ^ terms / value := by
  let z := 1 - value / baseline
  have hvalue : 0 < value := (by positivity : 0 < baseline / 8).trans_le lower
  have hz : 0 ≤ z := sub_nonneg.mpr ((div_le_one positive).mpr upper)
  have hzle : z ≤ (7 / 8 : ℝ) := by
    have h := (le_div_iff₀ positive).mpr
      (show (1 / 8 : ℝ) * baseline ≤ value by linarith)
    change 1 - value / baseline ≤ 7 / 8
    linarith
  have series (k : ℕ) : (∑ j ∈ Finset.range k, z ^ j) * (1 - z) = 1 - z ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  change |((∑ j ∈ Finset.range terms, z ^ j) / baseline) -
    1 / value| ≤ (7 / 8 : ℝ) ^ terms / value
  have eval : (∑ j ∈ Finset.range terms, z ^ j) / baseline =
      (1 - z ^ terms) / value := by
    apply (eq_div_iff hvalue.ne').mpr
    calc
      _ = (∑ j ∈ Finset.range terms, z ^ j) * (value / baseline) := by ring
      _ = (∑ j ∈ Finset.range terms, z ^ j) * (1 - z) := by
        congr 1
        dsimp [z]
        ring
      _ = _ := series terms
  have sub_one : 1 - z ^ terms - 1 = -(z ^ terms) := by ring
  rw [eval, ← sub_div, sub_one, abs_div, abs_neg, abs_of_nonneg (pow_nonneg hz _), abs_of_pos hvalue]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hz hzle _) hvalue.le

/-- The normalized von Mangoldt prefix, including precisely the prime powers up to x. -/
noncomputable def normalizedMangoldtPrefix (x : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 x, Λ m / Real.log m

theorem normalizedMangoldtPrefix_eq_primePowers (x bound : ℕ)
    (large : x < 2 ^ (bound + 1)) :
    normalizedMangoldtPrefix x =
      ∑ pe ∈ ((Nat.primesLE x) ×ˢ Finset.Icc 1 bound).filter (fun pe => pe.1 ^ pe.2 ≤ x),
        (1 / (pe.2 : ℝ)) := by
  classical
  let pairs := ((Nat.primesLE x) ×ˢ Finset.Icc 1 bound).filter (fun pe => pe.1 ^ pe.2 ≤ x)
  let powers := (Finset.Icc 2 x).filter IsPrimePow
  have memPairs {p k : ℕ} : (p, k) ∈ pairs ↔
      p.Prime ∧ p ≤ x ∧ 1 ≤ k ∧ k ≤ bound ∧ p ^ k ≤ x := by
    simp [pairs, Nat.mem_primesLE, and_assoc, and_left_comm, and_comm]
  have memPowers {m : ℕ} : m ∈ powers ↔ 2 ≤ m ∧ m ≤ x ∧ IsPrimePow m := by
    simp [powers, and_assoc]
  have base_le (p k : ℕ) (prime : p.Prime) (positive : 1 ≤ k) : p ≤ p ^ k := by
    simpa only [pow_one] using Nat.pow_le_pow_right prime.pos positive
  calc
    normalizedMangoldtPrefix x = ∑ m ∈ powers, Λ m / Real.log m := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro m inIcc excluded
      have notPower : ¬ IsPrimePow m := fun good => excluded (Finset.mem_filter.mpr ⟨inIcc, good⟩)
      rw [vonMangoldt_eq_zero_iff.mpr notPower, zero_div]
    _ = ∑ pe ∈ pairs, 1 / (pe.2 : ℝ) := by
      symm
      refine Finset.sum_bij (fun pe _ => pe.1 ^ pe.2) ?_ ?_ ?_ ?_
      · rintro ⟨p, k⟩ h
        obtain ⟨prime, _, positive, _, below⟩ := memPairs.mp h
        exact memPowers.mpr
          ⟨prime.two_le.trans (base_le p k prime positive), below,
            (isPrimePow_nat_iff _).mpr ⟨p, k, prime, positive, rfl⟩⟩
      · rintro ⟨p, k⟩ ha ⟨q, l⟩ hb h
        obtain ⟨prime, _, positive, _, _⟩ := memPairs.mp ha
        obtain ⟨prime', _, _, _, _⟩ := memPairs.mp hb
        change p ^ k = q ^ l at h
        have dvd : p ∣ q ^ l := h ▸ dvd_pow_self p (by omega)
        have pq := (Nat.prime_dvd_prime_iff_eq prime prime').mp (prime.dvd_of_dvd_pow dvd)
        subst q
        have kl : k = l := (pow_right_strictMono₀ prime.one_lt).injective h
        subst l
        rfl
      · intro m hm
        obtain ⟨_, mLe, primePower⟩ := memPowers.mp hm
        obtain ⟨p, k, prime, positive, rfl⟩ := (isPrimePow_nat_iff _).mp primePower
        have kLe : k ≤ bound := by
          by_contra! excess
          have lePower : 2 ^ (bound + 1) ≤ (2 : ℕ) ^ k :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have fromBase : (2 : ℕ) ^ k ≤ p ^ k := by gcongr; exact prime.two_le
          exact (not_le_of_gt large) (lePower.trans (fromBase.trans mLe))
        exact ⟨(p, k), memPairs.mpr
          ⟨prime, (base_le p k prime positive).trans mLe, positive, kLe, mLe⟩, rfl⟩
      · rintro ⟨p, k⟩ h
        obtain ⟨prime, _, positive, _, _⟩ := memPairs.mp h
        exact (normalized_mangoldt_at_prime_power prime positive).symm

/-- The number of primes whose displayed positive power is at most x. -/
def primePowersCount (x exponent : ℕ) : ℕ :=
  ((Nat.primesLE x).filter fun p => p ^ exponent ≤ x).card

theorem primePowersCount_one (x : ℕ) : primePowersCount x 1 = Nat.primeCounting x := by
  unfold primePowersCount
  rw [Finset.filter_true_of_mem]
  · exact Nat.primesLE_card_eq_primeCounting x
  · intro p hp
    simpa only [pow_one] using (Nat.mem_primesLE.mp hp).1

theorem normalizedMangoldtPrefix_grouped (x bound : ℕ) (large : x < 2 ^ (bound + 1)) :
    normalizedMangoldtPrefix x =
      ∑ k ∈ Finset.Icc 1 bound, (1 / (k : ℝ)) * (primePowersCount x k : ℝ) := by
  rw [normalizedMangoldtPrefix_eq_primePowers x bound large, Finset.sum_filter,
    Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_filter]
  simp [primePowersCount, mul_comm]

theorem normalizedMangoldtPrefix_at_root (x root exponent bound : ℕ) (positive : 0 < exponent)
    (rootSpec : ∀ a : ℕ, a ≤ root ↔ a ^ exponent ≤ x) (large : x < 2 ^ (bound + 1)) :
    normalizedMangoldtPrefix root =
      ∑ k ∈ Finset.Icc 1 (bound / exponent),
        (1 / (k : ℝ)) * (primePowersCount x (exponent * k) : ℝ) := by
  have rootPower : root ^ exponent ≤ x := (rootSpec root).mp le_rfl
  have root_le : root ≤ x := by
    by_cases zero : root = 0
    · simp [zero]
    · exact (show root ≤ root ^ exponent by
        simpa only [pow_one] using Nat.pow_le_pow_right (Nat.pos_of_ne_zero zero) positive).trans rootPower
  have boundRoot : root < 2 ^ (bound / exponent + 1) := by
    by_contra! exceeds
    have rem := Nat.mod_lt bound positive
    have eq := Nat.mod_add_div bound exponent
    have larger : bound + 1 ≤ (bound / exponent + 1) * exponent := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (bound / exponent) exponent]
      omega
    have low : (2 : ℕ) ^ (bound + 1) ≤ (2 : ℕ) ^ ((bound / exponent + 1) * exponent) :=
      Nat.pow_le_pow_right (by decide) larger
    have high : (2 : ℕ) ^ ((bound / exponent + 1) * exponent) ≤ root ^ exponent := by
      rw [pow_mul]
      gcongr
    exact (not_le_of_gt large) (low.trans (high.trans rootPower))
  rw [normalizedMangoldtPrefix_grouped root _ boundRoot]
  apply Finset.sum_congr rfl
  intro k hk
  have pos := (Finset.mem_Icc.mp hk).1
  have same : primePowersCount root k = primePowersCount x (exponent * k) := by
    unfold primePowersCount
    congr 1
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨p_le, prime⟩, p_pow⟩
      refine ⟨⟨p_le.trans root_le, prime⟩, ?_⟩
      rw [Nat.mul_comm exponent k, pow_mul]
      exact (rootSpec (p ^ k)).mp p_pow
    · rintro ⟨⟨_, prime⟩, p_pow⟩
      have h : p ^ k ≤ root := by
        apply (rootSpec (p ^ k)).mpr
        simpa only [← pow_mul, Nat.mul_comm k exponent] using p_pow
      have base : p ≤ p ^ k := by simpa only [pow_one] using Nat.pow_le_pow_right prime.pos pos
      exact ⟨⟨base.trans h, prime⟩, h⟩
  rw [same]

/-- Rounding the Möbius-weighted approximations to normalized Mangoldt prefixes gives π(x). -/
theorem rounded_primeCounting (x bound : ℕ) (positiveBound : 1 ≤ bound)
    (large : x < 2 ^ (bound + 1))
    (root : ℕ → ℕ) (rootSpec : ∀ d ∈ Finset.Icc 1 bound, ∀ a : ℕ, a ≤ root d ↔ a ^ d ≤ x)
    (approx : ℕ → ℚ) (epsilon : ℚ)
    (close : ∀ d ∈ Finset.Icc 1 bound,
      |(approx d : ℝ) - normalizedMangoldtPrefix (root d)| ≤ (epsilon : ℝ))
    (budget : (bound : ℚ) * epsilon < (1 / 2 : ℚ)) :
    ⌊(∑ d ∈ Finset.Icc 1 bound, ((μ d : ℚ) / d) * approx d) + (1 / 2 : ℚ)⌋ =
      (Nat.primeCounting x : ℤ) := by
  refine rounded_power_inversion bound positiveBound (fun k => (primePowersCount x k : ℚ))
    approx (Nat.primeCounting x : ℤ) ?_ epsilon ?_ budget
  · simp [primePowersCount_one]
  · intro d hd
    have h := close d hd
    rw [normalizedMangoldtPrefix_at_root x (root d) d bound (Finset.mem_Icc.mp hd).1
      (rootSpec d hd) large] at h
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact h

/-- The floor of the positive integer root, computed by bisection. -/
def floorRootBisect (x exponent fuel : ℕ) : ℕ :=
  firstAbove (fun a => a ^ exponent) x fuel 0 (x + 1) - 1

theorem floorRootBisect_spec (x exponent fuel : ℕ) (positive : 0 < exponent)
    (width : x + 1 ≤ 2 ^ fuel) (a : ℕ) :
    a ≤ floorRootBisect x exponent fuel ↔ a ^ exponent ≤ x := by
  let crossing := firstAbove (fun b => b ^ exponent) x fuel 0 (x + 1)
  have hzero : (0 : ℕ) ^ exponent ≤ x := by simp [zero_pow positive.ne']
  have le_power : x + 1 ≤ (x + 1) ^ exponent := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < x + 1) positive
  have hlast : x < (x + 1) ^ exponent := (by omega : x < x + 1).trans_le le_power
  obtain ⟨above, _, outside, inside⟩ :=
    firstAbove_spec (fun b => b ^ exponent) x fuel 0 (x + 1) (by omega) hzero hlast (by simpa using width)
  change 0 < crossing at above
  change x < crossing ^ exponent at outside
  change (crossing - 1) ^ exponent ≤ x at inside
  show a ≤ crossing - 1 ↔ a ^ exponent ≤ x
  constructor
  · intro h
    have hpow : a ^ exponent ≤ (crossing - 1) ^ exponent := by gcongr
    exact hpow.trans inside
  · intro h
    by_contra! notLe
    have lower : crossing ≤ a := by omega
    have hpow : crossing ^ exponent ≤ a ^ exponent := by gcongr
    exact (not_lt_of_ge (hpow.trans h)) outside

theorem rounded_primeCounting_of_bisected_roots (x bound : ℕ) (positiveBound : 1 ≤ bound)
    (large : x < 2 ^ (bound + 1)) (approx : ℕ → ℚ) (epsilon : ℚ)
    (close : ∀ d ∈ Finset.Icc 1 bound,
      |(approx d : ℝ) - normalizedMangoldtPrefix (floorRootBisect x d (bound + 1))| ≤ (epsilon : ℝ))
    (budget : (bound : ℚ) * epsilon < (1 / 2 : ℚ)) :
    ⌊(∑ d ∈ Finset.Icc 1 bound, ((μ d : ℚ) / d) * approx d) + (1 / 2 : ℚ)⌋ =
      (Nat.primeCounting x : ℤ) := by
  exact rounded_primeCounting x bound positiveBound large (fun d => floorRootBisect x d (bound + 1))
    (fun d hd => floorRootBisect_spec x d (bound + 1) (Finset.mem_Icc.mp hd).1 (by omega))
    approx epsilon close budget

/-- Replacing the angle by its scaled Euclidean quotient introduces at most 7/scale of error. -/
theorem cosine_quantization_error {a d scale quotient remainder : ℕ}
    (positiveDenominator : 0 < d) (positiveScale : 0 < scale)
    (division : d * quotient + remainder = scale * a) (remBounds : remainder < d) :
    |Real.cos (2 * Real.pi * ((a : ℝ) / d)) -
      Real.cos (2 * Real.pi * ((quotient : ℝ) / scale))| ≤ 7 / (scale : ℝ) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast positiveDenominator
  have hs : (0 : ℝ) < scale := by exact_mod_cast positiveScale
  have realDivision : (d : ℝ) * quotient + remainder = (scale : ℝ) * a := by
    exact_mod_cast division
  have difference : (a : ℝ) / d - (quotient : ℝ) / scale =
      (remainder : ℝ) / ((d : ℝ) * scale) := by
    field_simp
    nlinarith
  have normalized : |(a : ℝ) / d - (quotient : ℝ) / scale| ≤ 1 / (scale : ℝ) := by
    rw [difference, abs_of_nonneg (by positivity), div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ hs.le
    exact (div_le_one hd).mpr (by exact_mod_cast remBounds.le)
  have angleBound : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
  calc
    _ ≤ |2 * Real.pi * ((a : ℝ) / d) - 2 * Real.pi * ((quotient : ℝ) / scale)| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_cos.dist_le_mul
          (2 * Real.pi * ((a : ℝ) / d)) (2 * Real.pi * ((quotient : ℝ) / scale))
    _ = 2 * Real.pi * |(a : ℝ) / d - (quotient : ℝ) / scale| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    _ ≤ 2 * Real.pi * (1 / (scale : ℝ)) := mul_le_mul_of_nonneg_left normalized (by positivity)
    _ ≤ 7 * (1 / (scale : ℝ)) := mul_le_mul_of_nonneg_right angleBound (by positivity)
    _ = _ := by ring

/-- Error of the product of the three Ramanujan factors. -/
theorem ramanujan_product_error {a b c a' b' c' bound epsilon : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ bound + 1) (hc : |c| ≤ 2) (hbc : |b * c| ≤ 1)
    (ha' : |a' - a| ≤ epsilon) (hb' : |b' - b| ≤ epsilon) (hc' : |c' - c| ≤ epsilon)
    (nonnegative : 0 ≤ epsilon) (small : epsilon ≤ 1) :
    |a' * b' * c' - a * b * c| ≤ (2 * bound + 9) * epsilon := by
  have approxA : |a'| ≤ 2 := by
    calc
      _ = |(a' - a) + a| := by rw [sub_add_cancel]
      _ ≤ |a' - a| + |a| := abs_add_le _ _
      _ ≤ _ := by linarith
  have approxB : |b'| ≤ bound + 2 := by
    calc
      _ = |(b' - b) + b| := by rw [sub_add_cancel]
      _ ≤ |b' - b| + |b| := abs_add_le _ _
      _ ≤ _ := by linarith
  have approxAB : |a' * b'| ≤ 2 * (bound + 2) := by
    rw [abs_mul]
    exact mul_le_mul approxA approxB (abs_nonneg _) (by norm_num)
  have first : |(a' - a) * (b * c)| ≤ epsilon := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul ha' hbc (abs_nonneg _) nonnegative
  have second : |(a' * (b' - b)) * c| ≤ 4 * epsilon := by
    rw [abs_mul, abs_mul]
    have h := mul_le_mul (mul_le_mul approxA hb' (abs_nonneg _) (by norm_num)) hc
      (abs_nonneg _) (by positivity : 0 ≤ 2 * epsilon)
    linarith
  have third : |(a' * b') * (c' - c)| ≤ 2 * (bound + 2) * epsilon := by
    rw [abs_mul]
    exact mul_le_mul approxAB hc' (abs_nonneg _) (by linarith [abs_nonneg b'])
  calc
    _ = |(a' - a) * (b * c) + (a' * (b' - b)) * c + (a' * b') * (c' - c)| := by ring_nf
    _ ≤ |(a' - a) * (b * c)| + |(a' * (b' - b)) * c| + |(a' * b') * (c' - c)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ epsilon + 4 * epsilon + 2 * (bound + 2) * epsilon :=
      add_le_add (add_le_add first second) third
    _ = _ := by ring

/-- The Taylor coefficients of log(1+t) give a uniform geometric error for |t| ≤ 1/3. -/
theorem log_mantissa_error (t : ℝ) (bounded : |t| ≤ (1 / 3 : ℝ)) (terms : ℕ) :
    |(∑ j ∈ Finset.range terms, (-t) ^ (j + 1) / (j + 1)) + Real.log (1 + t)| ≤
      (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ (terms + 1) := by
  have interior : |-t| < 1 := by
    rw [abs_neg]
    exact bounded.trans_lt (by norm_num)
  have estimate := Real.abs_log_sub_add_sum_range_le interior terms
  rw [abs_neg, sub_neg_eq_add] at estimate
  have raised : |t| ^ (terms + 1) ≤ (1 / 3 : ℝ) ^ (terms + 1) :=
    pow_le_pow_left₀ (abs_nonneg _) bounded _
  calc
    _ ≤ |t| ^ (terms + 1) / (1 - |t|) := estimate
    _ ≤ (1 / 3 : ℝ) ^ (terms + 1) / (1 - |t|) :=
      div_le_div_of_nonneg_right raised (by linarith)
    _ ≤ (1 / 3 : ℝ) ^ (terms + 1) / (2 / 3 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = _ := by ring

/-- Lagrange's remainder for the cosine Taylor polynomial on |x| ≤ 7. -/
theorem cosine_taylor_error (x : ℝ) (degree : ℕ) (bounded : |x| ≤ 7) :
    |Real.cos x - taylorWithinEval Real.cos degree (Set.uIcc 0 x) 0 x| ≤
      (7 : ℝ) ^ (degree + 1) / (Nat.factorial (degree + 1) : ℝ) := by
  by_cases zero : x = 0
  · subst x
    rw [taylorWithinEval_self, sub_self, abs_zero]
    positivity
  obtain ⟨t, _, formula⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := degree) (Ne.symm zero) Real.contDiff_cos.contDiffOn
  have nonnegative : (0 : ℝ) ≤ (Nat.factorial (degree + 1) : ℝ) := by positivity
  rw [formula, sub_zero, abs_div, abs_mul, abs_pow, abs_of_nonneg nonnegative]
  apply div_le_div_of_nonneg_right _ nonnegative
  have h := mul_le_mul (Real.abs_iteratedDeriv_cos_le_one (degree + 1) t)
    (pow_le_pow_left₀ (abs_nonneg _) bounded (degree + 1)) (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
  simpa only [one_mul] using h

/-- Changing each coefficient by at most epsilon changes evaluation by at most terms*epsilon. -/
theorem coefficient_rounding_error (terms : ℕ) (original rounded : ℕ → ℝ)
    (x epsilon : ℝ) (inside : |x| ≤ 1) (nonnegative : 0 ≤ epsilon)
    (close : ∀ i < terms, |rounded i - original i| ≤ epsilon) :
    |(∑ i ∈ Finset.range terms, rounded i * x ^ i) -
      (∑ i ∈ Finset.range terms, original i * x ^ i)| ≤ terms * epsilon := by
  have each (i : ℕ) (member : i ∈ Finset.range terms) :
      |rounded i * x ^ i - original i * x ^ i| ≤ epsilon := by
    rw [← sub_mul, abs_mul, abs_pow]
    have powBound : |x| ^ i ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) inside i
    simpa only [mul_one] using
      mul_le_mul (close i (Finset.mem_range.mp member)) powBound
        (pow_nonneg (abs_nonneg _) _) nonnegative
  simpa only [Finset.card_range] using
    sum_error_bound (Finset.range terms) (fun i => rounded i * x ^ i)
      (fun i => original i * x ^ i) epsilon each

/-- The integer band [2^(shift+1), 2^(shift+2)) normalizes to [-1/3,1/3]. -/
theorem bit_band_normalization {m shift : ℕ}
    (lower : 2 ^ (shift + 1) ≤ m) (upper : m < 2 ^ (shift + 2)) :
    |((m : ℝ) - 3 * (2 : ℝ) ^ shift) / (3 * (2 : ℝ) ^ shift)| ≤ (1 / 3 : ℝ) := by
  have low : (2 : ℝ) ^ (shift + 1) ≤ m := by exact_mod_cast lower
  have high : (m : ℝ) < (2 : ℝ) ^ (shift + 2) := by exact_mod_cast upper
  rw [pow_succ] at low
  rw [pow_add] at high
  norm_num at high
  have denom : 0 < 3 * (2 : ℝ) ^ shift := by positivity
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ denom).mpr
    linarith
  · apply (div_le_iff₀ denom).mpr
    linarith

theorem log_at_normalized_argument {m center : ℝ} (positiveM : 0 < m) (positiveCenter : 0 < center) :
    Real.log m = Real.log center + Real.log (1 + (m - center) / center) := by
  have split : 1 + (m - center) / center = m / center := by field_simp; ring
  rw [split, Real.log_div positiveM.ne' positiveCenter.ne']
  ring

end PIM

#print axioms PIM.sum_primitive_roots_eq_moebius
#print axioms PIM.ramanujan_cos
#print axioms PIM.vonMangoldt_cos
#print axioms PIM.moebius_power_coefficient
#print axioms PIM.normalized_mangoldt_at_prime_power
#print axioms PIM.sum_error_bound
#print axioms PIM.finite_power_inversion
#print axioms PIM.firstAbove_spec
#print axioms PIM.firstAbove_is_nextPrime
#print axioms PIM.truncated_power_inversion
#print axioms PIM.exact_rational_round
#print axioms PIM.inversion_error_bound
#print axioms PIM.rounded_power_inversion
#print axioms PIM.nextPrimeFromCount_spec
#print axioms PIM.reciprocal_geometric_error
#print axioms PIM.normalizedMangoldtPrefix_eq_primePowers
#print axioms PIM.normalizedMangoldtPrefix_at_root
#print axioms PIM.rounded_primeCounting
#print axioms PIM.floorRootBisect_spec
#print axioms PIM.rounded_primeCounting_of_bisected_roots
#print axioms PIM.cosine_quantization_error
#print axioms PIM.ramanujan_product_error
#print axioms PIM.log_mantissa_error
#print axioms PIM.cosine_taylor_error
#print axioms PIM.coefficient_rounding_error
#print axioms PIM.bit_band_normalization
#print axioms PIM.log_at_normalized_argument
