import EthFollowup.ModP.Final
import pim_phase16_arithnet

namespace PIM

open Groundwork Groundwork.Prog EthFollowup.ModP EthFollowup.Factoring

/-- Ten equal-width fields, packed little endian. Trailing bits are unused. -/
def field (w : List Bool) (index : ℕ) : ℕ :=
  let k := w.length / 10
  (Groundwork.ofWord w / 2 ^ (k * index)) % 2 ^ k

def decodeQuery (w : List Bool) : Query :=
  ⟨field w 0, field w 1, field w 2, field w 3, field w 4, field w 5, field w 6,
    field w 7, field w 8, field w 9⟩


def queryDigits (q : Query) : List Nat :=
  [q.limit, q.scale, q.modulus, q.vLower, q.vUpper, q.mLower, q.mUpper,
    q.angleResidue, q.vResidue, q.mResidue]

def encodeQuery (fieldWidth : Nat) (q : Query) : List Bool :=
  padR (10 * fieldWidth) (Nat.bits (packDigits (2 ^ fieldWidth) (queryDigits q)))

theorem encoded_query_length (fieldWidth : Nat) (q : Query)
    (fits : ∀ value ∈ queryDigits q, value < 2 ^ fieldWidth) :
    (encodeQuery fieldWidth q).length = 10 * fieldWidth := by
  have h := packDigits_lt (base := 2 ^ fieldWidth) (digits := queryDigits q) fits
  have h' : packDigits (2 ^ fieldWidth) (queryDigits q) < 2 ^ (10 * fieldWidth) := by
    simpa only [queryDigits, List.length_cons, List.length_nil, ← Nat.pow_mul,
      Nat.mul_comm fieldWidth 10] using h
  exact length_padR_of_le (bits_length_le h')

private theorem ofWord_encodeQuery (fieldWidth : Nat) (q : Query) :
    Groundwork.ofWord (encodeQuery fieldWidth q) = packDigits (2 ^ fieldWidth) (queryDigits q) := by
  rw [encodeQuery, gofWord_eq_leVal, leVal_padR, bits_eq_encodeNat, leVal_encodeNat]

theorem decoded_encoded_query (fieldWidth : Nat) (q : Query)
    (fits : ∀ value ∈ queryDigits q, value < 2 ^ fieldWidth) :
    decodeQuery (encodeQuery fieldWidth q) = q := by
  have selected (i : Nat) (hi : i < 10) :
      field (encodeQuery fieldWidth q) i = (queryDigits q).getD i 0 := by
    unfold field
    dsimp only
    rw [encoded_query_length fieldWidth q fits,
      Nat.mul_div_cancel_left fieldWidth (by decide : 0 < 10), ofWord_encodeQuery,
      Nat.pow_mul]
    exact packDigits_get (by positivity) _ fits i (by simpa [queryDigits] using hi)
  cases q
  simp [decodeQuery, selected, queryDigits]

private theorem field_poly (index : ℕ) :
    PolyT fun y : List Bool × List Bool => field y.1 index := by
  let half : (List Bool × List Bool) → ℕ := fun y => y.1.length / 10
  have hb : Unary half :=
    Unary.of_le len_fst_unary (PolyT.div len_fst_unary.poly (PolyT.const 10))
      (fun _ => Nat.div_le_self _ _)
  exact PolyT.mod (PolyT.div_pow gofWord_fst_polyT (PolyT.const 2)
    (PolyT.mul hb.poly (PolyT.const index))) (PolyT.two_pow hb)

private def descriptor (y : List Bool × List Bool) : Desc :=
  ramanujanDesc (b y.1.length) (ℓ y.1.length) (decodeQuery y.1)

private theorem descriptor_poly : PolyT descriptor := by
  have hb := b_unary len_fst_unary
  have hℓ := ℓ_unary len_fst_unary
  have slots (index : ℕ) :
      PolyT fun y : List Bool × List Bool => PIM.limbs (b y.1.length) (ℓ y.1.length) (field y.1 index) :=
    toLimbs_polyT hb hℓ (field_poly index)
  have hl0 := slots 0
  have hl1 := slots 1
  have hl2 := slots 2
  have hl3 := slots 3
  have hl4 := slots 4
  have hl5 := slots 5
  have hl6 := slots 6
  have hl7 := slots 7
  have hl8 := slots 8
  have hl9 := slots 9
  have one : PolyT fun y : List Bool × List Bool => PIM.limbs (b y.1.length) (ℓ y.1.length) 1 :=
    toLimbs_polyT hb hℓ (PolyT.const 1)
  have two : PolyT fun y : List Bool × List Bool => PIM.limbs (b y.1.length) (ℓ y.1.length) 2 :=
    toLimbs_polyT hb hℓ (PolyT.const 2)
  unfold descriptor ramanujanDesc decodeQuery
  dsimp only [Query.limit, Query.scale, Query.modulus, Query.vLower, Query.vUpper, Query.mLower,
    Query.mUpper, Query.angleResidue, Query.vResidue, Query.mResidue]
  fun_prop

def ramanujanArithSpec : ArithSpec where
  nf w := w.length
  nf_le _ := le_rfl
  nf_unary := len_unary
  R _ := 0
  R_le _ := Nat.zero_le _
  R_poly := PolyT.const 0
  desc := descriptor
  desc_poly := descriptor_poly
  cD := 14336
  cA_le y := by
    norm_num [descriptor, ramanujanDesc, cA, Desc.nP, Desc.nQ, Desc.nC]
  wf w π _ :=
    ramanujanDesc_wellFormed (b w.length) (ℓ w.length) (nB w.length) (decodeQuery w)

private def countSpec : GR.QuerySpec where
  pre _ := false
  small _ := []
  q1 _ := []
  q2 _ := []
  fin triple := Nat.bits triple.2.1

private theorem countSpec_pre : PolyT countSpec.pre := PolyT.const false
private theorem countSpec_small : PolyT countSpec.small := PolyT.const []
private theorem countSpec_q1 : PolyT countSpec.q1 := PolyT.const []
private theorem countSpec_q2 : PolyT countSpec.q2 := PolyT.const []
private theorem countSpec_fin : PolyT countSpec.fin := by
  show PolyT fun q : List Bool × ℕ × ℕ => Nat.bits q.2.1
  fun_prop

/-- A single uniform machine counts the displayed arithmetic descriptor. -/
theorem ramanujan_desc_TM_rate :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (C : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ w : List Bool, GraphProblems.Outputs M w
        (Nat.bits ((descriptor (w, [])).count w.length))
        ⌊(C : ℝ) * 2 ^ ((C : ℝ) * w.length / Real.sqrt (Real.logb 2 (w.length + 2)))⌋₊ := by
  obtain ⟨pk, hQ, _, hOk, _⟩ :=
    ramanujanArithSpec.pkg_exists tabAF_polyT ramanujanArithSpec.prep_polyT
  have length (w : List Bool) :
      (GR.answerQ pk countSpec w).length ≤ pk.qb * (w.length + 2) := by
    have queryLength : ([] : List Bool).length ≤ pk.R w := by simp
    have h := pk.Q_lt w [] (hOk w) queryLength
    change (Nat.bits (pk.Q w [])).length ≤ pk.qb * (w.length + 2)
    exact bits_length_le h
  obtain ⟨M, C, finite, run⟩ := GR.queryM_TM pk countSpec
    countSpec_pre countSpec_small countSpec_q1 countSpec_q2 countSpec_fin length
    (fun w _ => hOk w) (by intro w _; simp [countSpec]) (by intro w _; simp [countSpec])
  refine ⟨M, C, finite, ?_⟩
  intro w
  have h := run w
  change GraphProblems.Outputs M w (Nat.bits (pk.Q w [])) _ at h
  rw [hQ] at h
  exact h

theorem field_lt (w : List Bool) (i : ℕ) : field w i < 2 ^ (w.length / 10) := by
  exact Nat.mod_lt _ (by positivity)

private theorem field_bound (w : List Bool) (i : ℕ) :
    field w i < 2 ^ nB w.length :=
  (field_lt w i).trans_le
    (Nat.pow_le_pow_right (by norm_num) ((Nat.div_le_self _ _).trans (le_nB _)))

private theorem descriptor_count_eq (w : List Bool) (long : 2 ≤ w.length)
    (valid : ValidResidues (decodeQuery w)) :
    (descriptor (w, [])).count w.length =
      (admittedInBox (decodeQuery w) (2 ^ nB w.length)).card := by
  have hdata (v : Nat) (hv : v ∈ queryConstants (decodeQuery w)) :
      v < 2 ^ (b w.length * ℓ w.length) := by
    have constant : 2 < 2 ^ (b w.length * ℓ w.length) :=
      (show 2 < 2 ^ (2 : ℕ) by decide).trans_le (two_pow_le_bl (long.trans (le_nB _)))
    have bounded (i : Nat) : field w i < 2 ^ (b w.length * ℓ w.length) := by
      simpa only [nB, Nat.mul_comm (ℓ w.length)] using field_bound w i
    simp only [queryConstants, decodeQuery, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h | h | h | h | h | h | h | h | h | h | h <;> subst v
    all_goals first | exact Nat.lt_trans (by decide : 1 < 2) constant | exact constant | exact bounded _
  have count := ramanujanDesc_count_eq (decodeQuery w) valid
    (field_bound w 0) (field_bound w 1) hdata
  exact count

/-- The same uniform machine returns the count of primitive witnesses in the decoded query. -/
theorem ramanujan_query_TM_rate :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (C : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ w : List Bool, 2 ≤ w.length → ValidResidues (decodeQuery w) →
        GraphProblems.Outputs M w (Nat.bits ((admittedInBox (decodeQuery w) (2 ^ nB w.length)).card))
          ⌊(C : ℝ) * 2 ^ ((C : ℝ) * w.length / Real.sqrt (Real.logb 2 (w.length + 2)))⌋₊ := by
  obtain ⟨M, C, finite, run⟩ := ramanujan_desc_TM_rate
  refine ⟨M, C, finite, ?_⟩
  intro w long valid
  have h := run w
  rwa [descriptor_count_eq w long valid] at h

/-- The verified uniform machine can be invoked on the ten natural query fields. -/
theorem encoded_ramanujan_query_TM_rate :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (C : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ (q : Query) (w : ℕ), 0 < w →
        (∀ value ∈ queryDigits q, value < 2 ^ w) → ValidResidues q →
        GraphProblems.Outputs M (encodeQuery w q)
          (Nat.bits ((admittedInBox q (2 ^ nB (10 * w))).card))
          ⌊(C : ℝ) * 2 ^ ((C : ℝ) * (10 * w) / Real.sqrt (Real.logb 2 (10 * w + 2)))⌋₊ := by
  obtain ⟨M, C, finite, run⟩ := ramanujan_query_TM_rate
  refine ⟨M, C, finite, ?_⟩
  intro q w positive fits valid
  have long : 2 ≤ (encodeQuery w q).length := by
    rw [encoded_query_length w q fits]
    omega
  have dec : decodeQuery (encodeQuery w q) = q := decoded_encoded_query w q fits
  have result := run (encodeQuery w q) long (dec.symm ▸ valid)
  rw [dec, encoded_query_length w q fits] at result
  exact result


end PIM

#print axioms PIM.ramanujan_desc_TM_rate
#print axioms PIM.ramanujan_query_TM_rate
#print axioms PIM.decoded_encoded_query
#print axioms PIM.encoded_ramanujan_query_TM_rate
