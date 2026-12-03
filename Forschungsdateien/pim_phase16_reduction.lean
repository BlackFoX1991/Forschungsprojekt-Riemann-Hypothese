import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Size
import pim_phase16_arithnet
import pim_phase16_number

namespace PIM

open scoped BigOperators

/-- A query covering the whole prefix with no residue restrictions. -/
def prefixQuery (x scale : ℕ) : Query :=
  ⟨x, scale, 1, 2, x, 2, x, 0, 0, 0⟩

private theorem prefix_mem (x scale bound : ℕ) (large : x < bound) (t : Fin 3 → ℕ) :
    t ∈ admittedInBox (prefixQuery x scale) bound ↔
      0 < t 0 ∧ 2 ≤ t 1 ∧ 0 < t 2 ∧ t 2 ≤ t 0 ∧ t 0 * t 1 ≤ x ∧ (t 2).Coprime (t 0) := by
  classical
  simp only [admittedInBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  change ((∀ i, t i < bound) ∧ Admitted (prefixQuery x scale) ⟨t 0, t 1, t 2⟩) ↔ _
  constructor
  · rintro ⟨_, h⟩
    exact ⟨h.region.dPositive, h.region.vAtLeastTwo, h.region.aPositive,
      h.region.aBound, h.region.mBound, h.coprime⟩
  · rintro ⟨hd, hv, ha, hda, product, coprime⟩
    have hd' : t 0 ≤ t 0 * t 1 := by simpa using Nat.mul_le_mul_left (t 0) (show 1 ≤ t 1 by omega)
    have hv' : t 1 ≤ t 0 * t 1 := by simpa using Nat.mul_le_mul_right (t 1) hd
    have hm : 2 ≤ t 0 * t 1 := hv.trans hv'
    constructor
    · intro i
      fin_cases i
      · exact (hd'.trans product).trans_lt large
      · exact (hv'.trans product).trans_lt large
      · exact ((hda.trans hd').trans product).trans_lt large
    · refine ⟨⟨hd, hv, ha, hda, product, hv, hv'.trans product, hm, product⟩, coprime, ?_, ?_, ?_⟩
      all_goals exact Nat.mod_one _

noncomputable def ramanujanWeight (d v a : ℕ) : ℝ :=
  Real.cos (2 * Real.pi * a / d) * Real.log (v : ℝ) / Real.log (d * v : ℕ)

private noncomputable def indexedWitnesses (x : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ × ℕ, ℕ) := by
  classical
  exact (Finset.Icc 2 x).sigma fun m =>
    (m.divisorsAntidiagonal.filter fun dv => 2 ≤ dv.2).sigma fun dv =>
      (Finset.Icc 1 dv.1).filter fun a => a.Coprime dv.1

private theorem indexed_mem {x m d v a : ℕ} :
    ⟨m, ⟨(d, v), a⟩⟩ ∈ indexedWitnesses x ↔
      2 ≤ m ∧ m ≤ x ∧ d * v = m ∧ m ≠ 0 ∧ 2 ≤ v ∧ 1 ≤ a ∧ a ≤ d ∧ a.Coprime d := by
  classical
  simp [indexedWitnesses, Nat.mem_divisorsAntidiagonal, and_assoc]

private theorem prefix_as_indexed (x : ℕ) :
    normalizedMangoldtPrefix x =
      ∑ e ∈ indexedWitnesses x, ramanujanWeight e.2.1.1 e.2.1.2 e.2.2 := by
  classical
  unfold normalizedMangoldtPrefix indexedWitnesses
  simp only [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  rw [vonMangoldt_cos, div_eq_mul_inv, Finset.sum_mul]
  have subset : m.divisorsAntidiagonal.filter (fun dv => 2 ≤ dv.2) ⊆ m.divisorsAntidiagonal :=
    Finset.filter_subset _ _
  rw [← Finset.sum_subset subset]
  · apply Finset.sum_congr rfl
    intro dv hdv
    have equal := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hdv).1).1
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    simp only [ramanujanWeight, equal, div_eq_mul_inv]
  · intro dv hdv notKept
    have notLarge : ¬ 2 ≤ dv.2 := fun h => notKept (Finset.mem_filter.mpr ⟨hdv, h⟩)
    have hv : dv.2 = 0 ∨ dv.2 = 1 := by omega
    rcases hv with h | h <;> simp [h]

/-- The real-weighted prefix is exactly the sum over the ArithNet points before residue partitioning. -/
theorem normalizedMangoldtPrefix_eq_witness_sum (x scale bound : ℕ) (large : x < bound) :
    normalizedMangoldtPrefix x =
      ∑ t ∈ admittedInBox (prefixQuery x scale) bound, ramanujanWeight (t 0) (t 1) (t 2) := by
  classical
  rw [prefix_as_indexed]
  refine Finset.sum_bij (fun e _ => ![e.2.1.1, e.2.1.2, e.2.2]) ?_ ?_ ?_ ?_
  · rintro ⟨m, ⟨⟨d, v⟩, a⟩⟩ h
    obtain ⟨_, limit, product, nonzero, hv, ha, had, coprime⟩ := indexed_mem.mp h
    have hd : 0 < d := by
      by_contra! h
      have : d = 0 := by omega
      simp [this] at product
      exact nonzero product.symm
    exact (prefix_mem x scale bound large _).mpr ⟨hd, hv, ha, had, product.le.trans limit, coprime⟩
  · rintro ⟨m, ⟨⟨d, v⟩, a⟩⟩ h ⟨m', ⟨⟨d', v'⟩, a'⟩⟩ h' equal
    have h0 := congrFun equal (0 : Fin 3)
    have h1 := congrFun equal (1 : Fin 3)
    have h2 := congrFun equal (2 : Fin 3)
    change d = d' at h0
    change v = v' at h1
    change a = a' at h2
    subst d' v' a'
    have hm := (indexed_mem.mp h).2.2.1.symm.trans (indexed_mem.mp h').2.2.1
    subst m'
    rfl
  · intro t ht
    obtain ⟨hd, hv, ha, hda, limit, coprime⟩ := (prefix_mem x scale bound large t).mp ht
    have prod : 2 ≤ t 0 * t 1 := hv.trans (by simpa using Nat.mul_le_mul_right (t 1) hd)
    refine ⟨⟨t 0 * t 1, ⟨(t 0, t 1), t 2⟩⟩,
      indexed_mem.mpr ⟨prod, limit, rfl, by omega, hv, ha, hda, coprime⟩, ?_⟩
    funext i
    fin_cases i <;> rfl
  · intro e _
    rfl

/-- The prefix has at most x² points, including the case of an empty prefix. -/
theorem prefix_witness_card_le (x scale bound : ℕ) (large : x < bound) :
    (admittedInBox (prefixQuery x scale) bound).card ≤ x ^ 2 := by
  let address (t : Fin 3 → ℕ) := t 0 * (t 1 - 1) + (t 2 - 1)
  let encode (t : Fin 3 → ℕ) := (t 0 - 1, address t)
  have boundByPairs :
      (admittedInBox (prefixQuery x scale) bound).card ≤
        (Finset.range x ×ˢ Finset.range x).card := by
    apply Finset.card_le_card_of_injOn encode
    · intro t ht
      have h := (prefix_mem x scale bound large t).mp ht
      have hd : t 0 ≤ t 0 * t 1 := by
        simpa using Nat.mul_le_mul_left (t 0) (show 1 ≤ t 1 by omega)
      have split : t 0 * t 1 = t 0 * (t 1 - 1) + t 0 := by
        have eq : t 1 = (t 1 - 1) + 1 := by omega
        conv_lhs => rw [eq, Nat.mul_add, Nat.mul_one]
      apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_range.mpr
        change t 0 - 1 < x
        omega
      · apply Finset.mem_range.mpr
        change t 0 * (t 1 - 1) + (t 2 - 1) < x
        omega
    · intro t ht u hu eq
      have h := (prefix_mem x scale bound large t).mp ht
      have h' := (prefix_mem x scale bound large u).mp hu
      have first := congrArg Prod.fst eq
      change t 0 - 1 = u 0 - 1 at first
      have divisor : t 0 = u 0 := by omega
      have last := congrArg Prod.snd eq
      change address t = address u at last
      have dt := division_unique h.1 (show t 2 - 1 < t 0 by omega) (word := address t) rfl
      have du := division_unique h'.1 (show u 2 - 1 < u 0 by omega) (word := address u) rfl
      rw [← last, ← divisor] at du
      have quotient := dt.1.trans du.1.symm
      have remainder := dt.2.trans du.2.symm
      funext i
      fin_cases i
      · exact divisor
      · change t 1 = u 1
        omega
      · change t 2 = u 2
        omega
  simpa [Finset.card_product, pow_two] using boundByPairs

/-- Integer coefficients of the three factors in one bit-length region. -/
structure RamanujanPolynomial where
  factor : ℤ
  angle : List ℤ
  v : List ℤ
  m : List ℤ
  vCenter : ℤ
  mCenter : ℤ

/-- The scaled weight before reduction modulo a prime. -/
def RamanujanPolynomial.eval (p : RamanujanPolynomial) (angle v m : ℤ) : ℤ :=
  p.factor * horner p.angle angle * horner p.v (v - p.vCenter) * horner p.m (m - p.mCenter)

theorem RamanujanPolynomial.eval_mod (p : RamanujanPolynomial) (q angle v m : ℕ) :
    p.eval angle v m ≡ p.eval (angle % q : ℕ) (v % q : ℕ) (m % q : ℕ) [ZMOD (q : ℤ)] := by
  have reduce (x : ℕ) : (x : ℤ) % (q : ℤ) = ((x % q : ℕ) : ℤ) % (q : ℤ) := by
    rw [Int.natCast_emod, Int.emod_emod]
  have ha : horner p.angle angle ≡ horner p.angle (angle % q : ℕ) [ZMOD (q : ℤ)] :=
    horner_residue p.angle (reduce angle)
  have hv : horner p.v ((v : ℤ) - p.vCenter) ≡
      horner p.v (((v % q : ℕ) : ℤ) - p.vCenter) [ZMOD (q : ℤ)] :=
    centered_horner_residue p.v (reduce v)
  have hm : horner p.m ((m : ℤ) - p.mCenter) ≡
      horner p.m (((m % q : ℕ) : ℤ) - p.mCenter) [ZMOD (q : ℤ)] :=
    centered_horner_residue p.m (reduce m)
  exact (((Int.ModEq.refl p.factor).mul ha).mul hv).mul hm

def bitLengthGroup (t : Fin 3 → ℕ) : ℕ × ℕ :=
  ((t 1).size, (t 0 * t 1).size)

def bitLengthGroups (bits : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc 2 bits ×ˢ Finset.Icc 2 bits

/-- The actual box bounds used for one bit-length group. -/
def groupQuery (x scale : ℕ) (g : ℕ × ℕ) : Query :=
  ⟨x, scale, 1, 2 ^ (g.1 - 1), 2 ^ g.1 - 1, 2 ^ (g.2 - 1), 2 ^ g.2 - 1, 0, 0, 0⟩

private theorem size_iff_band (a bits : ℕ) (positive : 0 < bits) :
    a.size = bits ↔ 2 ^ (bits - 1) ≤ a ∧ a ≤ 2 ^ bits - 1 := by
  have hp : 0 < (2 : ℕ) ^ bits := by positivity
  constructor
  · intro h
    have high : a < 2 ^ bits := Nat.size_le.mp h.le
    refine ⟨?_, by omega⟩
    by_contra! bad
    have low := Nat.size_le.mpr bad
    omega
  · intro h
    have high : a.size ≤ bits := Nat.size_le.mpr (by omega)
    by_contra! neq
    have low : a.size ≤ bits - 1 := by omega
    exact (not_lt_of_ge h.1) (Nat.size_le.mp low)

theorem bitLengthGroup_mem {x scale bound bits : ℕ} (large : x < bound)
    (fits : x < 2 ^ bits) {t : Fin 3 → ℕ}
    (mem : t ∈ admittedInBox (prefixQuery x scale) bound) :
    bitLengthGroup t ∈ bitLengthGroups bits := by
  obtain ⟨hd, hv, _, _, hm, _⟩ := (prefix_mem x scale bound large t).mp mem
  have vle : t 1 ≤ t 0 * t 1 := by simpa using Nat.mul_le_mul_right (t 1) hd
  have size_bounds (a : ℕ) (lo : 2 ≤ a) (hi : a ≤ x) : a.size ∈ Finset.Icc 2 bits := by
    apply Finset.mem_Icc.mpr
    refine ⟨?_, Nat.size_le.mpr (hi.trans_lt fits)⟩
    by_contra! bad
    have hsmall := Nat.size_le.mp (show a.size ≤ 1 by omega)
    norm_num at hsmall
    omega
  exact Finset.mem_product.mpr ⟨size_bounds (t 1) hv (vle.trans hm),
    size_bounds (t 0 * t 1) (hv.trans vle) hm⟩

/-- Filtering the prefix by the two bit lengths is exactly the bounded ArithNet box. -/
theorem group_fiber (x scale bound : ℕ) (large : x < bound) (g : ℕ × ℕ)
    (gv : 2 ≤ g.1) (gm : 2 ≤ g.2) :
    ((admittedInBox (prefixQuery x scale) bound).filter fun t => bitLengthGroup t = g) =
      admittedInBox (groupQuery x scale g) bound := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨ht, sized⟩ := Finset.mem_filter.mp ht
    have box := (Finset.mem_filter.mp ht).1
    obtain ⟨hd, hv, ha, had, limit, coprime⟩ := (prefix_mem x scale bound large t).mp ht
    have sv : (t 1).size = g.1 := congrArg Prod.fst sized
    have sm : (t 0 * t 1).size = g.2 := congrArg Prod.snd sized
    obtain ⟨vlo, vhi⟩ := (size_iff_band _ _ (by omega)).mp sv
    obtain ⟨mlo, mhi⟩ := (size_iff_band _ _ (by omega)).mp sm
    refine Finset.mem_filter.mpr ⟨box, ?_⟩
    change Admitted (groupQuery x scale g) ⟨t 0, t 1, t 2⟩
    refine ⟨⟨hd, hv, ha, had, limit, vlo, vhi, mlo, mhi⟩, coprime, ?_, ?_, ?_⟩
    all_goals exact Nat.mod_one _
  · intro ht
    have h := (Finset.mem_filter.mp ht).2
    change Admitted (groupQuery x scale g) ⟨t 0, t 1, t 2⟩ at h
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact (prefix_mem x scale bound large t).mpr ⟨h.region.dPositive, h.region.vAtLeastTwo,
        h.region.aPositive, h.region.aBound, h.region.mBound, h.coprime⟩
    · exact Prod.ext
        ((size_iff_band _ _ (by omega)).mpr ⟨h.region.vLower, h.region.vUpper⟩)
        ((size_iff_band _ _ (by omega)).mpr ⟨h.region.mLower, h.region.mUpper⟩)

/-- A scaled weight evaluated on the three natural data coordinates of a witness. -/
def scaledWitnessWeight (poly : RamanujanPolynomial) (scale : ℕ) (t : Fin 3 → ℕ) : ℤ :=
  poly.eval ((scale * t 2) / t 0 : ℕ) (t 1) (t 0 * t 1 : ℕ)

noncomputable def groupNumerator (x scale bound : ℕ) (g : ℕ × ℕ)
    (poly : RamanujanPolynomial) : ℤ :=
  ∑ t ∈ admittedInBox (groupQuery x scale g) bound, scaledWitnessWeight poly scale t

/-- One residue of the exact numerator is obtained using only unweighted counts. -/
theorem groupNumerator_mod {width length bound : ℕ} (x scale : ℕ) (g : ℕ × ℕ)
    (poly : RamanujanPolynomial) (modulus : ℕ) (positive : 0 < modulus)
    (limitFits : x < bound) (scaleFits : scale < bound)
    (fits : ∀ r ∈ residueKeys modulus, ∀ value ∈
      queryConstants (withResidues { groupQuery x scale g with modulus := modulus } r),
      value < 2 ^ (width * length)) :
    let q := { groupQuery x scale g with modulus := modulus }
    groupNumerator x scale bound g poly ≡
      (∑ r ∈ residueKeys modulus,
        ((ramanujanDesc width length (withResidues q r)).countB width bound : ℤ) *
          poly.eval r.1 r.2.1 r.2.2) [ZMOD (modulus : ℤ)] := by
  let q := { groupQuery x scale g with modulus := modulus }
  exact descriptor_weighted_sum_mod q positive limitFits scaleFits fits
    (scaledWitnessWeight poly scale) (fun r => poly.eval r.1 r.2.1 r.2.2)
    (fun t _ => poly.eval_mod modulus ((scale * t 2) / t 0) (t 1) (t 0 * t 1))

noncomputable def prefixNumerator (x scale bound bits : ℕ)
    (polys : (ℕ × ℕ) → RamanujanPolynomial) : ℤ :=
  ∑ g ∈ bitLengthGroups bits, groupNumerator x scale bound g (polys g)

/-- Pointwise accuracy transfers to the total numerator used for the exact rounding. -/
theorem prefixNumerator_error (x scale bound bits denominator : ℕ)
    (large : x < bound) (fits : x < 2 ^ bits) (polys : (ℕ × ℕ) → RamanujanPolynomial)
    (epsilon : ℝ) (nonnegative : 0 ≤ epsilon)
    (close : ∀ g ∈ bitLengthGroups bits, ∀ t ∈ admittedInBox (groupQuery x scale g) bound,
      |(scaledWitnessWeight (polys g) scale t : ℝ) / denominator -
        ramanujanWeight (t 0) (t 1) (t 2)| ≤ epsilon) :
    |(prefixNumerator x scale bound bits polys : ℝ) / denominator -
        normalizedMangoldtPrefix x| ≤ (x : ℝ) ^ 2 * epsilon := by
  classical
  let points := admittedInBox (prefixQuery x scale) bound
  let value := fun t => (scaledWitnessWeight (polys (bitLengthGroup t)) scale t : ℝ) / denominator
  let exactValue := fun t : Fin 3 → ℕ => ramanujanWeight (t 0) (t 1) (t 2)
  have maps (t) (ht : t ∈ points) : bitLengthGroup t ∈ bitLengthGroups bits :=
    bitLengthGroup_mem large fits ht
  have rewriteNumerator : (prefixNumerator x scale bound bits polys : ℝ) / denominator =
      ∑ t ∈ points, value t := by
    unfold prefixNumerator groupNumerator
    simp only [Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to maps value]
    apply Finset.sum_congr rfl
    intro g hg
    obtain ⟨gv, gm⟩ := Finset.mem_product.mp hg
    have fiber := group_fiber x scale bound large g (Finset.mem_Icc.mp gv).1 (Finset.mem_Icc.mp gm).1
    rw [show admittedInBox (groupQuery x scale g) bound =
      points.filter fun t => bitLengthGroup t = g from fiber.symm]
    apply Finset.sum_congr rfl
    intro t ht
    have sized := (Finset.mem_filter.mp ht).2
    simp only [value, sized, div_eq_mul_inv]
  rw [rewriteNumerator, normalizedMangoldtPrefix_eq_witness_sum x scale bound large]
  have estimate := sum_error_bound points value exactValue epsilon (by
    intro t ht
    have hg := maps t ht
    obtain ⟨gv, gm⟩ := Finset.mem_product.mp hg
    apply close (bitLengthGroup t) hg t
    rw [← group_fiber x scale bound large _ (Finset.mem_Icc.mp gv).1 (Finset.mem_Icc.mp gm).1]
    exact Finset.mem_filter.mpr ⟨ht, rfl⟩)
  have card : (points.card : ℝ) ≤ (x : ℝ) ^ 2 := by
    exact_mod_cast prefix_witness_card_le x scale bound large
  exact estimate.trans (mul_le_mul_of_nonneg_right card nonnegative)

/-- The sum across every bit-length group has the same reconstructed residue. -/
theorem prefixNumerator_mod (x scale bound bits width length modulus : ℕ)
    (polys : (ℕ × ℕ) → RamanujanPolynomial) (positive : 0 < modulus)
    (limitFits : x < bound) (scaleFits : scale < bound)
    (fits : ∀ g ∈ bitLengthGroups bits, ∀ r ∈ residueKeys modulus, ∀ value ∈
      queryConstants (withResidues { groupQuery x scale g with modulus := modulus } r),
      value < 2 ^ (width * length)) :
    prefixNumerator x scale bound bits polys ≡
      (∑ g ∈ bitLengthGroups bits, ∑ r ∈ residueKeys modulus,
        let q := { groupQuery x scale g with modulus := modulus }
        ((ramanujanDesc width length (withResidues q r)).countB width bound : ℤ) *
          (polys g).eval r.1 r.2.1 r.2.2) [ZMOD (modulus : ℤ)] := by
  apply Int.ModEq.sum
  intro g hg
  exact groupNumerator_mod x scale g (polys g) modulus positive limitFits scaleFits (fits g hg)

/-- The scaled numerators on all computed roots round to the exact prime count. -/
theorem roundedPrefixNumerators (x bits scale bound denominator : ℕ)
    (bitsPositive : 1 ≤ bits) (limitFits : x < bound) (xFits : x < 2 ^ bits)
    (polys : (ℕ × ℕ) → RamanujanPolynomial) (epsilon : ℚ)
    (nonnegative : 0 ≤ epsilon) (budget : (bits : ℚ) * ((x : ℚ) ^ 2 * epsilon) < 1 / 2)
    (pointwise : ∀ y ≤ x, ∀ g ∈ bitLengthGroups bits,
      ∀ t ∈ admittedInBox (groupQuery y scale g) bound,
        |(scaledWitnessWeight (polys g) scale t : ℝ) / denominator -
          ramanujanWeight (t 0) (t 1) (t 2)| ≤ (epsilon : ℝ)) :
    let approx := fun d =>
      (prefixNumerator (floorRootBisect x d (bits + 1)) scale bound bits polys : ℚ) / denominator
    ⌊(∑ d ∈ Finset.Icc 1 bits, ((ArithmeticFunction.moebius d : ℚ) / d) * approx d) + 1 / 2⌋ =
      (Nat.primeCounting x : ℤ) := by
  have xLarge : x < 2 ^ (bits + 1) :=
    xFits.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  apply rounded_primeCounting_of_bisected_roots x bits bitsPositive xLarge
    (epsilon := (x : ℚ) ^ 2 * epsilon)
  · intro d hd
    let y := floorRootBisect x d (bits + 1)
    have dpos : 0 < d := (Finset.mem_Icc.mp hd).1
    have power : y ^ d ≤ x := (floorRootBisect_spec x d (bits + 1) dpos (by omega) y).mp le_rfl
    have yLe : y ≤ x := by
      by_cases zero : y = 0
      · simp [zero]
      · have h := Nat.pow_le_pow_right (Nat.pos_of_ne_zero zero) dpos
        rw [pow_one] at h
        exact h.trans power
    have approx := prefixNumerator_error y scale bound bits denominator
      (yLe.trans_lt limitFits) (yLe.trans_lt xFits) polys (epsilon : ℝ)
      (by exact_mod_cast nonnegative) (pointwise y yLe)
    have realLe : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast yLe
    have square := pow_le_pow_left₀ (Nat.cast_nonneg y) realLe 2
    have estimate := approx.trans (mul_le_mul_of_nonneg_right square (by exact_mod_cast nonnegative))
    push_cast
    exact estimate
  · exact budget

/-- Compute the least nonnegative CRT representative and the combined modulus. -/
def crtRun (residue : ℕ → ℤ) : List ℕ → ℤ × ℕ
  | [] => (0, 1)
  | q :: rest =>
    let state := crtRun residue rest
    (crtExtend state.2 q state.1 (residue q) (Nat.gcdA state.2 q), state.2 * q)

theorem crtRun_modulus (residue : ℕ → ℤ) (moduli : List ℕ) :
    (crtRun residue moduli).2 = moduli.prod := by
  induction moduli with
  | nil => rfl
  | cons q qs ih => simp [crtRun, ih, Nat.mul_comm]

theorem crtRun_congruent {target : ℤ} (residue : ℕ → ℤ) (moduli : List ℕ)
    (positive : ∀ q ∈ moduli, 0 < q) (coprime : moduli.Pairwise Nat.Coprime)
    (congruent : ∀ q ∈ moduli, target ≡ residue q [ZMOD (q : ℤ)]) :
    0 < (crtRun residue moduli).2 ∧
      0 ≤ (crtRun residue moduli).1 ∧
      (crtRun residue moduli).1 < ((crtRun residue moduli).2 : ℤ) ∧
      (crtRun residue moduli).1 ≡ target [ZMOD ((crtRun residue moduli).2 : ℤ)] := by
  induction moduli with
  | nil => simp [crtRun, Int.ModEq]
  | cons q qs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp coprime
    obtain ⟨mpos, low, high, same⟩ := ih
      (fun m hm => positive m (List.mem_cons.mpr (.inr hm)))
      tail (fun m hm => congruent m (List.mem_cons.mpr (.inr hm)))
    have qpos := positive q List.mem_cons_self
    have cross : (crtRun residue qs).2.Coprime q := by
      rw [crtRun_modulus]
      exact (Nat.coprime_list_prod_right_iff.mpr first).symm
    have inverse : ((crtRun residue qs).2 : ℤ) * Nat.gcdA (crtRun residue qs).2 q ≡ 1 [ZMOD (q : ℤ)] := by
      simpa only [cross.gcd_eq_one, Nat.cast_one] using Int.gcd_a_modEq (crtRun residue qs).2 q
    have mposZ : 0 < ((crtRun residue qs).2 : ℤ) := by exact_mod_cast mpos
    have qposZ : 0 < (q : ℤ) := by exact_mod_cast qpos
    obtain ⟨lower, upper, modOld, modNew⟩ :=
      crtExtend_spec mposZ qposZ ⟨low, high⟩ inverse
    have both := (Int.modEq_and_modEq_iff_modEq_mul (by simpa using cross)).mp
      ⟨modOld.trans same, modNew.trans (congruent q List.mem_cons_self).symm⟩
    simpa only [crtRun, Nat.cast_mul] using ⟨Nat.mul_pos mpos qpos, lower, upper, both⟩

/-- Decode the centered signed representative of the combined residue. -/
def crtCentered (residue : ℕ → ℤ) (moduli : List ℕ) : ℤ :=
  let state := crtRun residue moduli
  if (state.2 : ℤ) < 2 * state.1 then state.1 - state.2 else state.1

theorem crtCentered_correct {target : ℤ} (residue : ℕ → ℤ) (moduli : List ℕ)
    (positive : ∀ q ∈ moduli, 0 < q) (coprime : moduli.Pairwise Nat.Coprime)
    (congruent : ∀ q ∈ moduli, target ≡ residue q [ZMOD (q : ℤ)])
    (small : 2 * |target| < (moduli.prod : ℤ)) :
    crtCentered residue moduli = target := by
  let m : ℤ := (crtRun residue moduli).2
  let a := (crtRun residue moduli).1
  obtain ⟨mpos, low, high, same⟩ := crtRun_congruent residue moduli positive coprime congruent
  have mposZ : 0 < m := by
    change 0 < ((crtRun residue moduli).2 : ℤ)
    exact_mod_cast mpos
  have boundTarget : -m < 2 * target ∧ 2 * target < m := by
    apply abs_lt.mp
    simpa [m, crtRun_modulus, abs_mul] using small
  have centerBounds : -m ≤ 2 * crtCentered residue moduli ∧ 2 * crtCentered residue moduli ≤ m := by
    change 0 ≤ a at low
    change a < m at high
    change -m ≤ 2 * (if m < 2 * a then a - m else a) ∧
      2 * (if m < 2 * a then a - m else a) ≤ m
    split <;> omega
  have preserved : crtCentered residue moduli ≡ target [ZMOD m] := by
    change (if m < 2 * a then a - m else a) ≡ target [ZMOD m]
    change a ≡ target [ZMOD m] at same
    split
    · have self : m ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.mpr (dvd_rfl)
      simpa only [sub_zero] using same.sub self
    · exact same
  exact unique_centered_reconstruction mposZ preserved (by omega) (by omega)

/-- Evaluate the modular numerator using a supplied routine for unweighted arithmetic counts. -/
def prefixResidueFromCounts (count : Query → ℕ) (x scale bits modulus : ℕ)
    (polys : (ℕ × ℕ) → RamanujanPolynomial) : ℤ :=
  ∑ g ∈ bitLengthGroups bits, ∑ r ∈ residueKeys modulus,
    let q := { groupQuery x scale g with modulus := modulus }
    (count (withResidues q r) : ℤ) * (polys g).eval r.1 r.2.1 r.2.2

theorem reconstructPrefixNumerator (count : Query → ℕ) (x scale bound bits width length : ℕ)
    (moduli : List ℕ) (polys : (ℕ × ℕ) → RamanujanPolynomial)
    (positive : ∀ q ∈ moduli, 0 < q) (coprime : moduli.Pairwise Nat.Coprime)
    (limitFits : x < bound) (scaleFits : scale < bound)
    (fits : ∀ modulus ∈ moduli, ∀ g ∈ bitLengthGroups bits, ∀ r ∈ residueKeys modulus,
      ∀ value ∈ queryConstants (withResidues { groupQuery x scale g with modulus := modulus } r),
        value < 2 ^ (width * length))
    (countCorrect : ∀ modulus ∈ moduli, ∀ g ∈ bitLengthGroups bits, ∀ r ∈ residueKeys modulus,
      let q := withResidues { groupQuery x scale g with modulus := modulus } r
      count q = (ramanujanDesc width length q).countB width bound)
    (large : 2 * |prefixNumerator x scale bound bits polys| < (moduli.prod : ℤ)) :
    crtCentered (fun q => prefixResidueFromCounts count x scale bits q polys) moduli =
      prefixNumerator x scale bound bits polys := by
  apply crtCentered_correct _ _ positive coprime _ large
  intro modulus hm
  have valid := prefixNumerator_mod x scale bound bits width length modulus polys
    (positive modulus hm) limitFits scaleFits (fits modulus hm)
  apply valid.trans
  unfold Int.ModEq
  congr 1
  unfold prefixResidueFromCounts
  apply Finset.sum_congr rfl
  intro g hg
  apply Finset.sum_congr rfl
  intro r hr
  dsimp only
  rw [countCorrect modulus hm g hg r hr]

/-- A common field width suffices for every query at a fixed input precision. -/
theorem groupConstants_fit (x scale bits width modulus : ℕ) (g : ℕ × ℕ) (r : ℕ × ℕ × ℕ)
    (widthLarge : 2 ≤ width) (bitsFit : bits ≤ width)
    (limitFit : x < 2 ^ width) (scaleFit : scale < 2 ^ width) (modulusFit : modulus < 2 ^ width)
    (groupMem : g ∈ bitLengthGroups bits) (residueMem : r ∈ residueKeys modulus) :
    ∀ value ∈ queryConstants (withResidues { groupQuery x scale g with modulus := modulus } r),
      value < 2 ^ width := by
  obtain ⟨gv, gm⟩ := Finset.mem_product.mp groupMem
  obtain ⟨gvMin, gvMax⟩ := Finset.mem_Icc.mp gv
  obtain ⟨gmMin, gmMax⟩ := Finset.mem_Icc.mp gm
  obtain ⟨ra, rvm⟩ := Finset.mem_product.mp residueMem
  obtain ⟨rv, rm⟩ := Finset.mem_product.mp rvm
  have twoFit : 2 < (2 : ℕ) ^ width :=
    (show 2 < (2 : ℕ) ^ 2 by decide).trans_le (Nat.pow_le_pow_right (by decide) widthLarge)
  have band (k : ℕ) (kmin : 2 ≤ k) (kmax : k ≤ bits) :
      2 ^ (k - 1) < (2 : ℕ) ^ width ∧ 2 ^ k - 1 < (2 : ℕ) ^ width := by
    have atMost : 2 ^ k ≤ (2 : ℕ) ^ width :=
      Nat.pow_le_pow_right (by decide) (kmax.trans bitsFit)
    refine ⟨(Nat.pow_lt_pow_right (by decide) (by omega) : (2 : ℕ) ^ (k - 1) < 2 ^ k)
      |>.trans_le atMost, ?_⟩
    have pos : 0 < (2 : ℕ) ^ k := by positivity
    omega
  obtain ⟨vlo, vhi⟩ := band g.1 gvMin gvMax
  obtain ⟨mlo, mhi⟩ := band g.2 gmMin gmMax
  intro value h
  simp only [queryConstants, withResidues, groupQuery, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst value
  all_goals first
    | exact one_lt_two.trans twoFit
    | exact twoFit
    | assumption
    | exact (Finset.mem_range.mp ra).trans modulusFit
    | exact (Finset.mem_range.mp rv).trans modulusFit
    | exact (Finset.mem_range.mp rm).trans modulusFit

/-- Exact prime counting from unweighted arithmetic counts and certified coefficients. -/
theorem primeCountFromArithmeticCounts (count : Query → ℕ)
    (x bits scale bound denominator width length : ℕ)
    (moduli : List ℕ) (polys : (ℕ × ℕ) → RamanujanPolynomial) (epsilon : ℚ)
    (bitsPositive : 1 ≤ bits) (limitFits : x < bound) (xFits : x < 2 ^ bits)
    (scaleFits : scale < bound) (positive : ∀ q ∈ moduli, 0 < q)
    (coprime : moduli.Pairwise Nat.Coprime)
    (fitConstants : ∀ y ≤ x, ∀ modulus ∈ moduli, ∀ g ∈ bitLengthGroups bits,
      ∀ r ∈ residueKeys modulus, ∀ value ∈
        queryConstants (withResidues { groupQuery y scale g with modulus := modulus } r),
          value < 2 ^ (width * length))
    (countCorrect : ∀ y ≤ x, ∀ modulus ∈ moduli, ∀ g ∈ bitLengthGroups bits,
      ∀ r ∈ residueKeys modulus,
        let q := withResidues { groupQuery y scale g with modulus := modulus } r
        count q = (ramanujanDesc width length q).countB width bound)
    (large : ∀ y ≤ x, 2 * |prefixNumerator y scale bound bits polys| < (moduli.prod : ℤ))
    (nonnegative : 0 ≤ epsilon) (budget : (bits : ℚ) * ((x : ℚ) ^ 2 * epsilon) < 1 / 2)
    (pointwise : ∀ y ≤ x, ∀ g ∈ bitLengthGroups bits,
      ∀ t ∈ admittedInBox (groupQuery y scale g) bound,
      |(scaledWitnessWeight (polys g) scale t : ℝ) / denominator -
        ramanujanWeight (t 0) (t 1) (t 2)| ≤ (epsilon : ℝ)) :
    let approx := fun d =>
      let y := floorRootBisect x d (bits + 1)
      (crtCentered (fun q => prefixResidueFromCounts count y scale bits q polys) moduli : ℚ) /
        denominator
    ⌊(∑ d ∈ Finset.Icc 1 bits, ((ArithmeticFunction.moebius d : ℚ) / d) * approx d) + 1 / 2⌋ =
      (Nat.primeCounting x : ℤ) := by
  let reconstruct (d : ℕ) :=
    let y := floorRootBisect x d (bits + 1)
    crtCentered (fun q => prefixResidueFromCounts count y scale bits q polys) moduli
  let ideal (d : ℕ) := prefixNumerator (floorRootBisect x d (bits + 1)) scale bound bits polys
  have xLarge : x < 2 ^ (bits + 1) :=
    xFits.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have agree (d : ℕ) (hd : d ∈ Finset.Icc 1 bits) : reconstruct d = ideal d := by
    let y := floorRootBisect x d (bits + 1)
    have dpos : 0 < d := (Finset.mem_Icc.mp hd).1
    have power : y ^ d ≤ x := (floorRootBisect_spec x d (bits + 1) dpos (by omega) y).mp le_rfl
    have yLe : y ≤ x := by
      by_cases zero : y = 0
      · simp [zero]
      · have h := Nat.pow_le_pow_right (Nat.pos_of_ne_zero zero) dpos
        rw [pow_one] at h
        exact h.trans power
    exact reconstructPrefixNumerator count y scale bound bits width length moduli polys positive
      coprime (yLe.trans_lt limitFits) scaleFits (fitConstants y yLe) (countCorrect y yLe) (large y yLe)
  have sumEq :
      (∑ d ∈ Finset.Icc 1 bits, ((ArithmeticFunction.moebius d : ℚ) / d) *
        ((reconstruct d : ℚ) / denominator)) =
      (∑ d ∈ Finset.Icc 1 bits, ((ArithmeticFunction.moebius d : ℚ) / d) *
        ((ideal d : ℚ) / denominator)) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [agree d hd]
  change ⌊(∑ d ∈ Finset.Icc 1 bits, ((ArithmeticFunction.moebius d : ℚ) / d) *
    ((reconstruct d : ℚ) / denominator)) + 1 / 2⌋ = _
  rw [sumEq]
  exact roundedPrefixNumerators x bits scale bound denominator bitsPositive limitFits xFits
    polys epsilon nonnegative budget pointwise

/-- The three scalar approximation errors and the angle discretization give the pointwise error. -/
theorem approximatedWitnessWeight_error (d v a scale bits : ℕ)
    (dpos : 0 < d) (vlarge : 2 ≤ v) (scalePos : 0 < scale) (fits : d * v < 2 ^ bits)
    (cosine logV inverseLogM epsilon : ℝ) (nonnegative : 0 ≤ epsilon) (small : epsilon ≤ 1)
    (angleError : 7 / (scale : ℝ) ≤ epsilon)
    (cosineError : |cosine - Real.cos (2 * Real.pi * (((scale * a / d : ℕ) : ℝ) / scale))| ≤ epsilon)
    (logError : |logV - Real.log (v : ℝ)| ≤ epsilon)
    (inverseError : |inverseLogM - 1 / Real.log (d * v : ℕ)| ≤ epsilon) :
    |cosine * logV * inverseLogM - ramanujanWeight d v a| ≤ (2 * (bits : ℝ) + 10) * epsilon := by
  let m := d * v
  let exactAngle := Real.cos (2 * Real.pi * ((a : ℝ) / d))
  let roundedAngle := Real.cos (2 * Real.pi * (((scale * a / d : ℕ) : ℝ) / scale))
  have vm : v ≤ m := by simpa [m] using Nat.mul_le_mul_right v dpos
  have vmCast : (v : ℝ) ≤ (m : ℝ) := by exact_mod_cast vm
  have vtwo : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast vlarge
  have vpos : (0 : ℝ) < v := by linarith
  have logNonnegative := Real.log_nonneg (show (1 : ℝ) ≤ v by linarith)
  have logL := Real.log_le_log vpos vmCast
  have logLower := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (vtwo.trans vmCast)
  have logPos : 0 < Real.log (m : ℝ) := by linarith [Real.log_two_gt_d9]
  have vFits : v ≤ 2 ^ bits := vm.trans (show m < 2 ^ bits from fits).le
  have logUpper := Real.log_le_log vpos (show (v : ℝ) ≤ (2 : ℝ) ^ bits by exact_mod_cast vFits)
  rw [Real.log_pow] at logUpper
  have logBound : |Real.log (v : ℝ)| ≤ (bits : ℝ) + 1 := by
    have h := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
      (show (0 : ℝ) ≤ bits by positivity)
    rw [abs_of_nonneg logNonnegative]
    linarith
  have invBound : |1 / Real.log (m : ℝ)| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ logPos).mpr
    linarith [Real.log_two_gt_d9]
  have logRatio : |Real.log (v : ℝ) * (1 / Real.log (m : ℝ))| ≤ 1 := by
    rw [mul_one_div, abs_of_nonneg (div_nonneg logNonnegative logPos.le)]
    exact (div_le_one logPos).mpr logL
  have factors := ramanujan_product_error (Real.abs_cos_le_one _) logBound invBound logRatio
    cosineError logError inverseError nonnegative small
  have quantized : |exactAngle - roundedAngle| ≤ epsilon :=
    (cosine_quantization_error dpos scalePos (Nat.div_add_mod (scale * a) d)
      (Nat.mod_lt _ dpos)).trans angleError
  have shift :
      |roundedAngle * Real.log (v : ℝ) * (1 / Real.log (m : ℝ)) - ramanujanWeight d v a| ≤ epsilon := by
    have eq : roundedAngle * Real.log (v : ℝ) * (1 / Real.log (m : ℝ)) - ramanujanWeight d v a =
        (roundedAngle - exactAngle) * (Real.log (v : ℝ) * (1 / Real.log (m : ℝ))) := by
      simp only [ramanujanWeight, m, exactAngle, div_eq_mul_inv]
      ring
    rw [eq, abs_mul, abs_sub_comm roundedAngle exactAngle]
    simpa only [mul_one] using mul_le_mul quantized logRatio (abs_nonneg _) nonnegative
  calc
    _ ≤ |cosine * logV * inverseLogM - roundedAngle * Real.log (v : ℝ) * (1 / Real.log (m : ℝ))| +
        |roundedAngle * Real.log (v : ℝ) * (1 / Real.log (m : ℝ)) - ramanujanWeight d v a| :=
      abs_sub_le _ _ _
    _ ≤ (2 * (bits : ℝ) + 9) * epsilon + epsilon := add_le_add factors shift
    _ = _ := by ring

theorem ramanujanWeight_abs_le_one {d v a : ℕ} (dpos : 0 < d) (vlarge : 2 ≤ v) :
    |ramanujanWeight d v a| ≤ 1 := by
  have vm : v ≤ d * v := by simpa using Nat.mul_le_mul_right v dpos
  have vmR : (v : ℝ) ≤ ((d * v : ℕ) : ℝ) := by exact_mod_cast vm
  have vtwo : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast vlarge
  have logV : 0 ≤ Real.log (v : ℝ) := Real.log_nonneg (by linarith)
  have logM : 0 < Real.log (d * v : ℕ) := Real.log_pos (by linarith)
  have ratio : |Real.log (v : ℝ) / Real.log (d * v : ℕ)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg logV logM.le)]
    exact (div_le_one logM).mpr (Real.log_le_log (by linarith) vmR)
  rw [ramanujanWeight, mul_div_assoc, abs_mul]
  simpa only [mul_one] using
    mul_le_mul (Real.abs_cos_le_one _) ratio (abs_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))

/-- A modulus product greater than twice this explicit bound permits signed reconstruction. -/
theorem prefixNumerator_abs_le (x scale bound bits denominator : ℕ)
    (large : x < bound) (fits : x < 2 ^ bits) (denPositive : 0 < denominator)
    (polys : (ℕ × ℕ) → RamanujanPolynomial) (epsilon : ℝ) (nonnegative : 0 ≤ epsilon)
    (small : epsilon ≤ 1)
    (close : ∀ g ∈ bitLengthGroups bits, ∀ t ∈ admittedInBox (groupQuery x scale g) bound,
      |(scaledWitnessWeight (polys g) scale t : ℝ) / denominator -
        ramanujanWeight (t 0) (t 1) (t 2)| ≤ epsilon) :
    |prefixNumerator x scale bound bits polys| ≤ (2 * x ^ 2 * denominator : ℕ) := by
  classical
  have normJ : |normalizedMangoldtPrefix x| ≤ (x : ℝ) ^ 2 := by
    rw [normalizedMangoldtPrefix_eq_witness_sum x scale bound large]
    let points := admittedInBox (prefixQuery x scale) bound
    calc
      _ ≤ ∑ t ∈ points, |ramanujanWeight (t 0) (t 1) (t 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ points, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro t ht
        have h := (prefix_mem x scale bound large t).mp ht
        exact ramanujanWeight_abs_le_one h.1 h.2.1
      _ = (points.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast prefix_witness_card_le x scale bound large
  let value : ℝ := (prefixNumerator x scale bound bits polys : ℝ) / denominator
  have error : |value - normalizedMangoldtPrefix x| ≤ (x : ℝ) ^ 2 * epsilon :=
    prefixNumerator_error x scale bound bits denominator large fits polys epsilon nonnegative close
  have approxAbs : |value| ≤ 2 * (x : ℝ) ^ 2 := by
    calc
      _ = |(value - normalizedMangoldtPrefix x) + normalizedMangoldtPrefix x| := by
        rw [sub_add_cancel]
      _ ≤ |value - normalizedMangoldtPrefix x| + |normalizedMangoldtPrefix x| := abs_add_le _ _
      _ ≤ (x : ℝ) ^ 2 * epsilon + (x : ℝ) ^ 2 := add_le_add error normJ
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left small (show 0 ≤ (x : ℝ) ^ 2 by positivity)
        linarith
  have denPos : 0 < (denominator : ℝ) := by exact_mod_cast denPositive
  change |(prefixNumerator x scale bound bits polys : ℝ) / denominator| ≤ _ at approxAbs
  rw [abs_div, abs_of_nonneg denPos.le] at approxAbs
  have final := (div_le_iff₀ denPos).mp approxAbs
  exact_mod_cast final

end PIM

#print axioms PIM.normalizedMangoldtPrefix_eq_witness_sum
#print axioms PIM.prefix_witness_card_le
#print axioms PIM.RamanujanPolynomial.eval_mod
#print axioms PIM.group_fiber
#print axioms PIM.groupNumerator_mod
#print axioms PIM.prefixNumerator_error
#print axioms PIM.prefixNumerator_mod
#print axioms PIM.roundedPrefixNumerators
#print axioms PIM.crtCentered_correct
#print axioms PIM.reconstructPrefixNumerator
#print axioms PIM.groupConstants_fit
#print axioms PIM.primeCountFromArithmeticCounts
#print axioms PIM.approximatedWitnessWeight_error
#print axioms PIM.prefixNumerator_abs_le
