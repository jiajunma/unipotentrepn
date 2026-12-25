import CombUnipotent.CountingProof.OddWeight
import CombUnipotent.CountingProof.QuaternionicFixed

/-!
# Counting Propositions 10.1, 10.2 and the combinatorial equality in §8.4

The parameter sets of the two papers use different shapes. The map
below keeps the primitive selection as a label and moves its painting
onto the special shape. It preserves the ordered signature, even when
the two B labels are counted separately.
-/

namespace DualPart

open SignatureCounts

variable {dp : DualPart} {w : PPSet} {γ : RootType}

noncomputable def toSpecial (hg : GoodParity dp γ) (hw : w ∈ selections dp γ) :
    Paintings dp γ w ≃ Paintings dp γ ∅ :=
  match γ with
  | .Bplus => (pairShiftB (Or.inl rfl) dp w).symm
  | .Bminus => (pairShiftB (Or.inr rfl) dp w).symm
  | .D => pairShiftD hg hw
  | .C => pairShiftAllC hg hw
  | .M => (pairShiftM dp w).symm

theorem toSpecial_signature (hg : GoodParity dp γ) (hw : w ∈ selections dp γ)
    (τ : Paintings dp γ w) : (toSpecial hg hw τ).val.signature = τ.val.signature := by
  have hb (h : γ = .Bplus ∨ γ = .Bminus) :
      ((pairShiftB h dp w).symm τ).val.signature = τ.val.signature := by
    rw [← pairShiftB_signature (w := w) h ((pairShiftB h dp w).symm τ),Equiv.apply_symm_apply]
  cases γ with
  | Bplus => exact hb (Or.inl rfl)
  | Bminus => exact hb (Or.inr rfl)
  | D => exact pairShiftD_signature hg hw τ
  | C => exact pairShiftAllC_signature hg hw τ
  | M =>
    have he : ∅ ∈ selections dp .M := Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [signature_CM (Or.inr rfl) hg he,signature_CM (Or.inr rfl) hg hw]

theorem prop_10_2 (hg : GoodParity dp γ) (hw : w ∈ selections dp γ) (u : Exponent) :
    cardAtSignature dp γ w u = cardAtSignature dp γ ∅ u :=
  cardAtSignature_of_equiv (toSpecial hg hw) (toSpecial_signature hg hw) u

theorem prop_10_2_sum (hg : GoodParity dp γ) (u : Exponent) :
    ∑ w ∈ selections dp γ, cardAtSignature dp γ w u =
      2 ^ (primitivePairs dp γ).card * cardAtSignature dp γ ∅ u := by
  rw [Finset.sum_congr rfl (fun _ hw ↦ prop_10_2 hg hw u),
    Finset.sum_const,smul_eq_mul,card_selections]

abbrev Selected (dp : DualPart) (γ : RootType) := {w // w ∈ selections dp γ}

abbrev Family (dp : DualPart) (γ : RootType) :=
  Σ w : Selected dp γ, Paintings dp γ w.val

abbrev Extended (dp : DualPart) (γ : RootType) :=
  Paintings dp γ ∅ × Selected dp γ

noncomputable def familyEquiv (hg : GoodParity dp γ) : Family dp γ ≃ Extended dp γ where
  toFun t := (toSpecial hg t.1.property t.2,t.1)
  invFun t := ⟨t.2,(toSpecial hg t.2.property).symm t.1⟩
  left_inv := by rintro ⟨w,t⟩; simp
  right_inv := by rintro ⟨t,w⟩; simp

noncomputable def fixedEquiv (hg : GoodParity dp γ) (u : Exponent) :
    {t : Family dp γ // t.2.val.signature = u} ≃
      {t : Extended dp γ // t.1.val.signature = u} :=
  (familyEquiv hg).subtypeEquiv fun t ↦ by
    change _ ↔ (toSpecial hg t.1.property t.2).val.signature = _
    rw [toSpecial_signature]

/-- Agreement of the two literal enumerations, including repetitions of
a signature from different paintings or different decorations. -/
theorem family_perm_extended (hg : GoodParity dp γ) :
    (familyTerms dp γ).Perm ((extended dp γ).map fun z ↦ z.1.signature) := by
  apply List.perm_iff_count.mpr
  intro u
  change coeff _ u = coeff _ u
  rw [familyTerms_coeff,extendedTerms_coeff,prop_10_2_sum hg,mul_comm]

theorem length_family_eq (hg : GoodParity dp γ) :
    (family dp γ).length = (extended dp γ).length := by
  simpa only [familyTerms,List.length_map] using (family_perm_extended hg).length_eq

/-- (8.15), retaining the ordered signature of (2.19). -/
def countGood (dp : DualPart) (γ : RootType) (u : Exponent) :=
  coeff (familyTerms dp γ) u

theorem countGood_eq (hg : GoodParity dp γ) (u : Exponent) :
    countGood dp γ u = 2 ^ (primitivePairs dp γ).card * coeff (signatureTerms dp γ ∅) u := by
  rw [countGood,familyTerms_coeff,prop_10_2_sum hg,signatureTerms_coeff]

theorem countGood_B (hg : GoodParity dp .Bplus) (u : Exponent) :
    countGood dp .Bplus u + countGood dp .Bminus u =
      2 ^ (primitivePairs dp .Bplus).card * coeff (termsB dp ∅) u := by
  have hm : GoodParity dp .Bminus := hg
  rw [countGood_eq hg,countGood_eq hm,termsB_coeff,signatureTerms_coeff,signatureTerms_coeff,
    mul_add]
  rfl

end DualPart

namespace Quaternionic

open DualPart BMSZ.Orbit
variable {dp : DualPart}

/-- No nonempty selection survives on a quaternionic signature fibre. -/
theorem count_special_C (h : OrbitInput dp .C) (z : Signs) :
    Nat.card {t : ExtC dp // t.2.sign = z} =
      Nat.card {t : paintC dp ∅ // t.sign = z} := by
  apply Nat.card_congr
  apply (reduceSelection (dp := dp) (γ := .C) (paintC dp) (empty_C h)).subtypeEquiv
  rintro ⟨⟨w,hw⟩,t⟩
  have he := empty_C h hw t
  subst w
  rfl

theorem count_special_D (h : OrbitInput dp .D) (z : Signs) :
    Nat.card {t : ExtD dp // t.2.signature = z} =
      Nat.card {t : paintD dp ∅ // t.signature = z} := by
  apply Nat.card_congr
  apply (reduceSelection (dp := dp) (γ := .D) (paintD dp) (empty_D h)).subtypeEquiv
  rintro ⟨⟨w,hw⟩,t⟩
  have he := empty_D h hw t
  subst w
  rfl

end Quaternionic
