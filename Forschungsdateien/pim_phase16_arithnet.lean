import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import EthFollowup.ModP.ArithDesc
import pim_phase16_core

namespace PIM
open EthFollowup.ModP

def limbs (width length value : Nat) : List Nat :=
  (List.range length).map fun i => value / 2 ^ (width * i) % 2 ^ width

private theorem limbs_decode {width length value : Nat}
    (fits : value < 2 ^ (width * length)) :
    limbsVal width (limbs width length value) = value := by
  calc
    limbsVal width (limbs width length value) =
      ∑ i ∈ Finset.range length, value / 2 ^ (width * i) % 2 ^ width * 2 ^ (width * i) := by
        simp only [limbsVal, limbs, List.length_map, List.length_range]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i < length := Finset.mem_range.mp hi
        simp [List.getD_eq_getElem?_getD, hi']
    _ = value := sum_limb width length value fits

private theorem limbs_bounds (width length value : Nat) :
    (limbs width length value).length ≤ length ∧
      ∀ y ∈ limbs width length value, y < 2 ^ width := by
  constructor
  · simp [limbs]
  · intro y hy
    simp only [limbs, List.mem_map] at hy
    obtain ⟨i, -, rfl⟩ := hy
    exact Nat.mod_lt _ (by positivity)

def queryConstants (q : Query) : List Nat :=
  [1, 2, q.limit, q.scale, q.modulus, q.angleResidue, q.vResidue, q.mResidue,
    q.vLower, q.vUpper, q.mLower, q.mUpper]

/-- The descriptor sent to Tulsyan's original arithmetic counting interface. -/
def ramanujanDesc (width length : Nat) (q : Query) : Desc :=
  let lit := limbs width length
  let prodTerm (i : Nat) : Term := ⟨1, .prod i⟩
  let varTerm (i : Nat) : Term := ⟨1, .lin i⟩
  let constTerm (n : Nat) : Term := ⟨1, .const (lit n)⟩
  let cmpConst (i : Nat) (r : CmpRel) (n : Nat) : CmpD := ⟨i, .const (lit n), r⟩
  { nV := 11
    pat := []
    prods := [⟨0, .var 1⟩, ⟨3, .var 4⟩, ⟨5, .var 0⟩, ⟨0, .var 6⟩,
      ⟨3, .const (lit q.scale)⟩, ⟨8, .const (lit q.modulus)⟩,
      ⟨9, .const (lit q.modulus)⟩, ⟨10, .const (lit q.modulus)⟩]
    chains := [
      ⟨[prodTerm 0], [varTerm 2]⟩,
      ⟨[prodTerm 1], [constTerm 1, prodTerm 2]⟩,
      ⟨[prodTerm 4], [prodTerm 3, varTerm 7]⟩,
      ⟨[varTerm 6], [prodTerm 5, constTerm q.angleResidue]⟩,
      ⟨[varTerm 1], [prodTerm 6, constTerm q.vResidue]⟩,
      ⟨[varTerm 2], [prodTerm 7, constTerm q.mResidue]⟩]
    cmps := [cmpConst 0 .ge 1, cmpConst 1 .ge 2, cmpConst 2 .le q.limit,
      cmpConst 3 .ge 1, ⟨3, .var 0, .le⟩, cmpConst 4 .ge 1, ⟨4, .var 0, .le⟩,
      ⟨7, .var 0, .lt⟩, cmpConst 1 .ge q.vLower, cmpConst 1 .le q.vUpper,
      cmpConst 2 .ge q.mLower, cmpConst 2 .le q.mUpper] }

theorem ramanujanDesc_wellFormed (width length bits : Nat) (q : Query) :
    (ramanujanDesc width length q).WFB width length bits := by
  have below (v : Nat) : ∀ y ∈ limbs width length v, y < 2 ^ width :=
    (limbs_bounds width length v).2
  constructor
  · simp [ramanujanDesc]
  · simp [ramanujanDesc, Operand.OK, limbs_bounds]
    (repeat' apply And.intro) <;> exact below _
  · simp [ramanujanDesc, Src.OK, limbs_bounds]
    (repeat' apply And.intro) <;> exact below _
  · simp [ramanujanDesc]
  · intro i hi j hj p hip hjp
    have hi' : i < 6 := hi
    have hj' : j < 6 := hj
    interval_cases i <;> interval_cases j <;>
      simp [ramanujanDesc, ChainD.HasProd] at hip hjp ⊢ <;> omega
  · simp [ramanujanDesc, Operand.OK, limbs_bounds]
    (repeat' apply And.intro) <;> exact below _

def readPoint (x : Nat → Nat) : Point :=
  ⟨x 0, x 1, x 3⟩

def readEvidence (x : Nat → Nat) : Evidence :=
  ⟨x 2, x 4, x 5, x 6, x 7, x 8, x 9, x 10⟩

/-- Evaluation in the upstream descriptor semantics is exactly our six-equation relation. -/
theorem ramanujanDesc_semantics {width length : Nat} (q : Query) (x : Nat → Nat)
    (fits : ∀ value ∈ queryConstants q, value < 2 ^ (width * length)) :
    (ramanujanDesc width length q).Sat width x ↔
      Satisfies q (readPoint x) (readEvidence x) := by
  have decode (value : Nat) (member : value ∈ queryConstants q) :
      limbsVal width (limbs width length value) = value :=
    limbs_decode (fits value member)
  have h1 := decode 1 (by simp [queryConstants])
  have h2 := decode 2 (by simp [queryConstants])
  have hLim := decode q.limit (by simp [queryConstants])
  have hSc := decode q.scale (by simp [queryConstants])
  have hMod := decode q.modulus (by simp [queryConstants])
  have hR := decode q.angleResidue (by simp [queryConstants])
  have hV := decode q.vResidue (by simp [queryConstants])
  have hM := decode q.mResidue (by simp [queryConstants])
  have hVl := decode q.vLower (by simp [queryConstants])
  have hVh := decode q.vUpper (by simp [queryConstants])
  have hMl := decode q.mLower (by simp [queryConstants])
  have hMh := decode q.mUpper (by simp [queryConstants])
  simp [Desc.Sat, ramanujanDesc, patMatch, CmpRel.Holds, Operand.eval, sideVal, ProdD.eval,
    Src.eval, h1, h2, hLim, hSc, hMod, hR, hV, hM, hVl, hVh, hMl, hMh]
  constructor
  · rintro ⟨⟨hd, hv, hm, ha, had, hb, hbd, hu, hvl, hvh, hml, hmh⟩,
      hprod, hinv, hangle, hr, hrv, hrm⟩
    refine ⟨⟨hd, hv, ha, had, hm, hvl, hvh, hml, hmh⟩,
      hprod, hb, hbd, hinv, hu, ?_, ?_, ?_, ?_⟩
    · simpa only [readPoint, readEvidence, Nat.mul_comm q.scale] using hangle
    · simpa only [readEvidence, Nat.mul_comm q.modulus] using hr
    · simpa only [readPoint, readEvidence, Nat.mul_comm q.modulus] using hrv
    · simpa only [readEvidence, Nat.mul_comm q.modulus] using hrm
  · intro h
    refine ⟨⟨h.region.dPositive, h.region.vAtLeastTwo, h.region.mBound, h.region.aPositive,
      h.region.aBound, h.bLower, h.bUpper, h.angleBound, h.region.vLower, h.region.vUpper,
      h.region.mLower, h.region.mUpper⟩, h.product, h.inverse, ?_, ?_, ?_, ?_⟩
    · simpa only [readPoint, readEvidence, Nat.mul_comm q.scale] using h.angle
    · simpa only [readEvidence, Nat.mul_comm q.modulus] using h.angleResidue
    · simpa only [readPoint, readEvidence, Nat.mul_comm q.modulus] using h.vResidue
    · simpa only [readEvidence, Nat.mul_comm q.modulus] using h.mResidue

private theorem solution_in_box {q : Query} {x : Nat → Nat} {bound : Nat}
    (hq : ValidResidues q) (hl : q.limit < bound) (hs : q.scale < bound)
    (sat : Satisfies q (readPoint x) (readEvidence x)) :
    ∀ i < 11, x i < bound := by
  obtain ⟨region, product, hlo, hhi, inverse, hU, angle, angleRes, vRes, mRes⟩ := sat
  obtain ⟨hd, hv, ha, had, hm, _, _, _, _⟩ := region
  simp only [readPoint, readEvidence] at *
  have hdLeM : x 0 ≤ x 2 := by
    rw [← product]
    simpa using Nat.mul_le_mul_left (x 0) (show 1 ≤ x 1 by omega)
  have hvLeM : x 1 ≤ x 2 := by
    rw [← product]
    simpa using Nat.mul_le_mul_right (x 1) (show 1 ≤ x 0 by omega)
  have hk : x 5 ≤ x 0 := by
    by_contra violation
    have over := Nat.mul_lt_mul_of_pos_right (show x 0 < x 5 by omega) hd
    have under := Nat.mul_le_mul had hhi
    omega
  have hR : x 6 ≤ q.scale := by
    by_contra violation
    have over := Nat.mul_lt_mul_of_pos_left (show q.scale < x 6 by omega) hd
    have under := Nat.mul_le_mul_left q.scale had
    rw [Nat.mul_comm q.scale (x 0)] at under
    omega
  have hQR : x 8 ≤ x 6 := by
    rw [(division_unique hq.modulusPositive hq.angleSmall angleRes).1]
    exact Nat.div_le_self _ _
  have hQV : x 9 ≤ x 1 := by
    rw [(division_unique hq.modulusPositive hq.vSmall vRes).1]
    exact Nat.div_le_self _ _
  have hQM : x 10 ≤ x 2 := by
    rw [(division_unique hq.modulusPositive hq.mSmall mRes).1]
    exact Nat.div_le_self _ _
  intro i hi
  interval_cases i <;> omega

private def pack (p : Point) (e : Evidence) : Fin 11 → Nat :=
  ![p.d, p.v, e.m, p.a, e.b, e.k, e.R, e.U, e.QR, e.QV, e.QM]

private def projectPoint (x : Fin 11 → Nat) : Fin 3 → Nat :=
  ![x 0, x 1, x 3]

private def tuplePoint (x : Fin 3 → Nat) : Point :=
  ⟨x 0, x 1, x 2⟩

private theorem tuplePoint_project (x : Fin 11 → Nat) :
    tuplePoint (projectPoint x) = readPoint (extV 11 x) := rfl

private theorem readPoint_pack (p : Point) (e : Evidence) :
    readPoint (extV 11 (pack p e)) = p := by
  cases p
  rfl

private theorem readEvidence_pack (p : Point) (e : Evidence) :
    readEvidence (extV 11 (pack p e)) = e := by
  cases e
  rfl

private theorem pack_read (x : Fin 11 → Nat) :
    pack (readPoint (extV 11 x)) (readEvidence (extV 11 x)) = x := by
  funext i
  fin_cases i <;> rfl

noncomputable def admittedInBox (q : Query) (bound : Nat) : Finset (Fin 3 → Nat) := by
  classical
  exact (Fintype.piFinset fun _ : Fin 3 => Finset.range bound).filter
    (fun t => Admitted q (tuplePoint t))

/-- The actual count used by Tulsyan is exactly the number of eligible primitive points. -/
theorem ramanujanDesc_count_eq {width length bound : Nat} (q : Query)
    (hq : ValidResidues q) (hl : q.limit < bound) (hs : q.scale < bound)
    (fits : ∀ value ∈ queryConstants q, value < 2 ^ (width * length)) :
    (ramanujanDesc width length q).countB width bound = (admittedInBox q bound).card := by
  classical
  let D := ramanujanDesc width length q
  let solutions : Finset (Fin 11 → Nat) :=
    (Fintype.piFinset fun _ : Fin 11 => Finset.range bound).filter (fun x => D.Sat width (extV 11 x))
  change solutions.card = (admittedInBox q bound).card
  have sound (a : Fin 11 → Nat) (ha : a ∈ solutions) :
      Satisfies q (readPoint (extV 11 a)) (readEvidence (extV 11 a)) :=
    (ramanujanDesc_semantics q _ fits).mp (Finset.mem_filter.mp ha).2
  refine Finset.card_bij (fun a _ => projectPoint a) ?_ ?_ ?_
  · intro a ha
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · have hb := Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1
      apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases i
      · exact hb 0
      · exact hb 1
      · exact hb 3
    · rw [tuplePoint_project]
      exact satisfies_implies_admitted hq (sound a ha)
  · intro a ha b hb same
    have points := (tuplePoint_project a).symm.trans
      ((congrArg tuplePoint same).trans (tuplePoint_project b))
    have evidence := solution_unique hq (sound a ha) (points.symm ▸ sound b hb)
    exact (pack_read a).symm.trans ((congrArg₂ pack points evidence).trans (pack_read b))
  · intro t ht
    have good := (Finset.mem_filter.mp ht).2
    obtain ⟨e, he⟩ := admitted_gives_solution good
    let a := pack (tuplePoint t) e
    have relation : Satisfies q (readPoint (extV 11 a)) (readEvidence (extV 11 a)) := by
      simpa only [a, readPoint_pack, readEvidence_pack] using he
    refine ⟨a, Finset.mem_filter.mpr ⟨?_, (ramanujanDesc_semantics q _ fits).mpr relation⟩, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      apply Finset.mem_range.mpr
      have h := solution_in_box hq hl hs relation i.val i.isLt
      simpa only [extV, dif_pos i.isLt] using h
    · funext i
      fin_cases i <;> rfl


/-- Summing the unweighted cardinalities with one residue weight per class
    computes the residue of the original weighted sum. -/
theorem weighted_sum_by_residue {α β : Type} [DecidableEq β]
    (points : Finset α) (keys : Finset β) (key : α → β)
    (actual : α → Int) (weight : β → Int) (modulus : Int)
    (maps : ∀ a ∈ points, key a ∈ keys)
    (congruent : ∀ a ∈ points, actual a ≡ weight (key a) [ZMOD modulus]) :
    (∑ a ∈ points, actual a) ≡
      (∑ k ∈ keys, ((points.filter fun a => key a = k).card : Int) * weight k) [ZMOD modulus] := by
  have congruence := Int.ModEq.sum congruent
  have grouped :
      (∑ a ∈ points, weight (key a)) =
        ∑ k ∈ keys, ((points.filter fun a => key a = k).card : Int) * weight k := by
    rw [← Finset.sum_fiberwise_of_maps_to' maps weight]
    simp
  simpa only [grouped] using congruence


/-- The same region, with no restriction on residues. -/
def unpartitioned (q : Query) : Query :=
  { q with modulus := 1, angleResidue := 0, vResidue := 0, mResidue := 0 }

def withResidues (q : Query) (r : Nat × Nat × Nat) : Query :=
  { q with angleResidue := r.1, vResidue := r.2.1, mResidue := r.2.2 }

def residueKey (q : Query) (t : Fin 3 → Nat) : Nat × Nat × Nat :=
  let p := tuplePoint t
  (((q.scale * p.a) / p.d) % q.modulus, p.v % q.modulus, (p.d * p.v) % q.modulus)

def residueKeys (modulus : Nat) : Finset (Nat × Nat × Nat) :=
  Finset.range modulus ×ˢ (Finset.range modulus ×ˢ Finset.range modulus)

theorem residue_fiber (q : Query) (bound : Nat) (r : Nat × Nat × Nat) :
    ((admittedInBox (unpartitioned q) bound).filter fun t => residueKey q t = r) =
      admittedInBox (withResidues q r) bound := by
  classical
  ext t
  simp only [admittedInBox, Finset.mem_filter]
  constructor
  · rintro ⟨⟨inBox, good⟩, keyEq⟩
    obtain ⟨region, coprime, _, _, _⟩ := good
    obtain ⟨hd, hv, ha, hba, hm, vl, vu, ml, mu⟩ := region
    exact ⟨inBox, ⟨⟨hd, hv, ha, hba, hm, vl, vu, ml, mu⟩, coprime,
      congrArg Prod.fst keyEq, congrArg (fun k => k.2.1) keyEq,
      congrArg (fun k => k.2.2) keyEq⟩⟩
  · rintro ⟨inBox, good⟩
    obtain ⟨region, coprime, aMod, vMod, mMod⟩ := good
    obtain ⟨hd, hv, ha, hba, hm, vl, vu, ml, mu⟩ := region
    refine ⟨⟨inBox, ⟨⟨hd, hv, ha, hba, hm, vl, vu, ml, mu⟩, coprime, ?_, ?_, ?_⟩⟩, ?_⟩
    · exact Nat.mod_one _
    · exact Nat.mod_one _
    · exact Nat.mod_one _
    · exact Prod.ext aMod (Prod.ext vMod mMod)

/-- The displayed unweighted descriptor counts reconstruct the weighted sum modulo the query modulus. -/
theorem descriptor_weighted_sum_mod {width length bound : Nat} (q : Query)
    (positive : 0 < q.modulus) (limitFits : q.limit < bound) (scaleFits : q.scale < bound)
    (fits : ∀ r ∈ residueKeys q.modulus, ∀ value ∈ queryConstants (withResidues q r),
      value < 2 ^ (width * length))
    (actual : (Fin 3 → Nat) → Int) (weight : Nat × Nat × Nat → Int)
    (congruent : ∀ t ∈ admittedInBox (unpartitioned q) bound,
      actual t ≡ weight (residueKey q t) [ZMOD (q.modulus : Int)]) :
    (∑ t ∈ admittedInBox (unpartitioned q) bound, actual t) ≡
      (∑ r ∈ residueKeys q.modulus,
        ((ramanujanDesc width length (withResidues q r)).countB width bound : Int) *
          weight r) [ZMOD (q.modulus : Int)] := by
  have maps (t : Fin 3 → Nat) (_ : t ∈ admittedInBox (unpartitioned q) bound) :
      residueKey q t ∈ residueKeys q.modulus := by
    simp only [residueKey, residueKeys, Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.mod_lt _ positive, Nat.mod_lt _ positive, Nat.mod_lt _ positive⟩
  have h := weighted_sum_by_residue (admittedInBox (unpartitioned q) bound)
    (residueKeys q.modulus) (residueKey q) actual weight q.modulus maps congruent
  have same :
      (∑ r ∈ residueKeys q.modulus,
        (((admittedInBox (unpartitioned q) bound).filter fun t => residueKey q t = r).card : Int) *
          weight r) =
      (∑ r ∈ residueKeys q.modulus,
        ((ramanujanDesc width length (withResidues q r)).countB width bound : Int) *
          weight r) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hvalid : ValidResidues (withResidues q r) := by
      simp only [residueKeys, Finset.mem_product, Finset.mem_range] at hr
      exact ⟨positive, hr.1, hr.2.1, hr.2.2⟩
    rw [residue_fiber, ramanujanDesc_count_eq _ hvalid limitFits scaleFits (fits r hr)]
  rwa [same] at h

/-- Extend a Chinese remainder reconstruction by one new modulus. -/
def crtExtend (m n a b inverse : Int) : Int :=
  a + m * (((b - a) * inverse) % n)

theorem crtExtend_spec {m n a b inverse : Int}
    (hm : 0 < m) (hn : 0 < n) (representative : 0 ≤ a ∧ a < m)
    (invertible : m * inverse ≡ 1 [ZMOD n]) :
    let result := crtExtend m n a b inverse
    0 ≤ result ∧ result < m * n ∧ result ≡ a [ZMOD m] ∧ result ≡ b [ZMOD n] := by
  let r := ((b - a) * inverse) % n
  have r_nonnegative : 0 ≤ r := Int.emod_nonneg _ hn.ne'
  have r_small : r < n := Int.emod_lt_of_pos _ hn
  have first : m * r ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.mpr ⟨r, rfl⟩
  have second : m * r ≡ b - a [ZMOD n] := by
    calc
      _ ≡ m * ((b - a) * inverse) [ZMOD n] :=
        (Int.mod_modEq ((b - a) * inverse) n).mul_left m
      _ = (b - a) * (m * inverse) := by ring
      _ ≡ b - a [ZMOD n] := by simpa using invertible.mul_left (b - a)
  change 0 ≤ a + m * r ∧ a + m * r < m * n ∧
    a + m * r ≡ a [ZMOD m] ∧ a + m * r ≡ b [ZMOD n]
  refine ⟨add_nonneg representative.1 (mul_nonneg hm.le r_nonnegative), ?_, ?_, ?_⟩
  · calc
      _ < m + m * r := by omega
      _ = m * (r + 1) := by ring
      _ ≤ m * n := mul_le_mul_of_nonneg_left (by omega) hm.le
  · simpa only [add_zero] using first.add_left a
  · have eq : a + (b - a) = b := by ring
    simpa only [eq] using second.add_left a

end PIM

#print axioms PIM.ramanujanDesc_wellFormed
#print axioms PIM.ramanujanDesc_semantics
#print axioms PIM.ramanujanDesc_count_eq
#print axioms PIM.weighted_sum_by_residue
#print axioms PIM.residue_fiber
#print axioms PIM.descriptor_weighted_sum_mod
#print axioms PIM.crtExtend_spec
