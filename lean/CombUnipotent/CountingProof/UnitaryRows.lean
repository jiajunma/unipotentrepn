import CombUnipotent.CountingProof.UnitaryAction
import CombUnipotent.CountingProof.UnitaryCoverings
import CombUnipotent.CountingProof.ReplaceUnitary

/-! # The determinant sheets at the actual ranks in Counting (6.19)

The ordinary odd-rank case has a covered bad factor. For a covered
ambient group, relevance forces even ambient rank, and both factors
are covered. The maps cover the full block image in both situations.
-/

noncomputable section

namespace BMSZ.Counting.Standard.UnitaryBlocks
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction Module
open BMSZ.UnitaryFock Covariant.Signature

variable {cv : Bool} {xs : DualPart} {z : Signs}

def badTag (cv : Bool) (xs : DualPart) : GroupLabel :=
  (cv || decide (xs.sum % 2 = 1), badSize cv xs / 2, badSize cv xs / 2)

def goodTag (cv : Bool) (xs : DualPart) (z : Signs) : GroupLabel :=
  (cv, TypeA.residual z (badSize cv xs / 2))

theorem bad_tag (cv : Bool) (xs : DualPart) :
    unitaryLabel (badTag cv xs).1 = badLabelA xs.sum (unitaryLabel cv) := by
  cases cv <;> by_cases he : xs.sum % 2 = 1 <;> simp [badTag, unitaryLabel, badLabelA, he]

theorem good_tag (h : URelevant cv xs z) :
    unitaryLabel (goodTag cv xs z).1 = goodLabelA xs.sum (unitaryLabel cv) := by
  have he := ((unitary_relevance_iff ..).mp h).1
  cases cv
  · rfl
  · simp at he
    simp [goodTag, unitaryLabel, goodLabelA, he]

theorem sheet_labels (cv : Bool) (xs : DualPart) (z : Signs) :
    cv = true → (badTag cv xs).1 = true ∧ (goodTag cv xs z).1 = true := by
  intro he
  subst cv
  exact ⟨rfl, rfl⟩

theorem ambient_tag (h : URelevant cv xs z) :
    ambient cv (badTag cv xs) (goodTag cv xs z) = (cv, z) := by
  obtain ⟨_, hp, hq⟩ := (unitary_relevance_iff ..).mp h
  exact Prod.ext rfl (Prod.ext (Nat.add_sub_of_le hp) (Nat.add_sub_of_le hq))

theorem unitary_cover_6_19 {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (Y : UnitaryData W) (hd : finrank ℂ W = xs.sum)
    (h : URelevant cv xs (Y.form.indices ⊤)) :
    let z := Y.form.indices ⊤
    let b := badTag cv xs
    let g := goodTag cv xs z
    let a := ambient cv b g
    unitaryLabel b.1 = badLabelA xs.sum (unitaryLabel cv) ∧
      unitaryLabel g.1 = goodLabelA xs.sum (unitaryLabel cv) ∧
      finrank ℂ (V b) = badSize cv xs ∧ finrank ℂ (V g) = goodRankA xs (unitaryLabel cv) ∧
      HermitianSplit (signatureSpace b).form ∧
      (∃ e : V a ≃ₗ[ℂ] W, Isometry.Preserves (signatureSpace a).form Y.form e) ∧
      IsCoveringMap (merge cv (sheet_labels cv xs z)).rangeRestrict := by
  let b := badTag cv xs
  let g := goodTag cv xs (Y.form.indices ⊤)
  have hb := unitary_6_23 Y (signatureSpace b) (signatureSpace g) h
    (signature_indices b) (signature_indices g)
  refine ⟨bad_tag _ _, good_tag h, hb.1, ?_, hb.2.1, ?_, merge_covering _⟩
  · obtain ⟨e, _⟩ := hb.2.2
    have hv := e.finrank_eq
    rw [finrank_prod, hb.1, hd] at hv
    have ha := ranks_add xs (unitaryLabel cv)
    rw [show badRankA xs (unitaryLabel cv) = badSize cv xs by
      rw [badRankA, unitary_parity]; rfl] at ha
    change finrank ℂ (V g) = _
    omega
  · rw [coordinates]
    exact congrArg Prod.snd (ambient_tag h)

end BMSZ.Counting.Standard.UnitaryBlocks
