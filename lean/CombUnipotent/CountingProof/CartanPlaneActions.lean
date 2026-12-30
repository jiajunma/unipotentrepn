import CombUnipotent.CountingProof.CartanPlaneSplit
import CombUnipotent.CountingProof.UnitaryRows
import CombUnipotent.CountingProof.SymplecticAction
import CombUnipotent.CountingProof.ParityLabels

/-! # The original bad factors and the actions of the two coverings -/

noncomputable section
namespace BMSZ.Counting.Standard.CartanPlane
open BMSZ BMSZ.Analysis BMSZ.Orbit BMSZ.Counting BMSZ.Counting.Standard
open BMSZ.Counting.Roots Module DualPart
open scoped Classical Pointwise

open BMSZ.TypeA BMSZ.UnitaryFock Covariant Covariant.Signature
open UnitaryBlocks Metaplectic

/-- The action on vectors forgets the phase of the unitary factor. -/
def unitaryAction (g : GroupLabel) : group g →* (V g ≃ₗ[ℂ] V g) :=
  (signatureSpace g).group.subtype.comp (action g)

theorem unitary_image (g : GroupLabel) (H : Subgroup (signatureSpace g).group) :
    (H.comap (action g)).map (unitaryAction g) = H.map (signatureSpace g).group.subtype :=
  image_pullback _ (action_onto g) _ _

theorem unitary_label (cv : Bool) (xs : DualPart) :
    unitaryLabel (badTag cv xs).1 = DualGroup.badFamily xs.sum (unitaryLabel cv) := by
  rw [bad_tag]
  cases cv <;> simp [unitaryLabel, badLabelA, DualGroup.badFamily]

theorem unitary_original {cv : Bool} {xs : DualPart} {z : Signs} (h : URelevant cv xs z) :
    let b := badTag cv xs
    let A := signatureSpace b
    finrank ℂ (V b) = badSize cv xs ∧ Test (badSize cv xs) ⊥ .A A ∧
      Test (badSize cv xs) ⊥ .cover A := by
  let b := badTag cv xs
  have hd : finrank ℂ (V b) = badSize cv xs := by
    rw [← (signatureSpace b).dimension, signature_indices]
    have hp := h.1
    dsimp only [b, badTag]
    omega
  have hs : SplitTest (V := V b) .A (signatureSpace b) := by
    change ((signatureSpace b).form.indices ⊤).1 = ((signatureSpace b).form.indices ⊤).2
    rw [signature_indices]
    rfl
  exact ⟨hd, (unitary_bot _ hd).mpr hs, (cover_bot _ hd).mpr hs⟩

theorem unitary_action (cv : Bool) (xs : DualPart)
    (H : Subgroup (group (badTag cv xs))) :
    let b := badTag cv xs
    let A := signatureSpace b
    let L := H.map (unitaryAction b)
    Test (badSize cv xs) L .A A ↔
      ∃ X : Submodule ℂ (V b),
        H ≤ (MulAction.stabilizer (V b ≃ₗ[ℂ] V b) X).comap (unitaryAction b) ∧
          X ≤ A.form.perp X ∧ 2 * finrank ℂ X = badSize cv xs :=
  unitary_iff _ _ _ _

/-- The action of the metaplectic bad factor, including Mp 0. -/
def mpAction (n : ℕ) : Mp n →* (V (balanced n) ≃ₗ[ℂ] V (balanced n)) :=
  (symplecticSpace n).group.subtype.comp (standardProjection n)

theorem mp_image (n : ℕ) (H : Subgroup (symplecticSpace n).group) :
    (H.comap (standardProjection n)).map (mpAction n) =
      H.map (symplecticSpace n).group.subtype :=
  image_pullback _ (standard_onto n) _ _

theorem mp_action (xs : DualPart) (H : Subgroup (Mp (nb xs .M))) :
    let n := nb xs .M
    let A := symplecticSpace n
    Test n (H.map (mpAction n)) (.classical .M) A ↔
      ∃ X : Submodule ℂ (V (balanced n)),
        H ≤ (MulAction.stabilizer (V (balanced n) ≃ₗ[ℂ] V (balanced n)) X).comap (mpAction n) ∧
          Isotropic A.space X ∧ finrank ℂ X = n :=
  classical_iff _ _ _ _

end BMSZ.Counting.Standard.CartanPlane
