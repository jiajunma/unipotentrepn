import CombUnipotent.LeviExtension.CompactModelImage
import CombUnipotent.LeviExtension.CompactModelInvariants

/-! # Compact-finite normalized induction in the tensor model -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}
  {S : Sections D X Y}

open FineExterior Analysis.OpenCell.Compact
open Analysis.StarExact.Decay

variable [IsTopologicalGroup G] [CompactSpace K] {A : Set (ℝ → K)}
  {L : Type} [Group L] {i : L →* H}

/-- Compact realization of the normalized induction with the whole
linear factor retained. The tensor on the right is formed with the
finite vectors for the smaller compact subgroup. -/
def compact_sections (s : CompactSections S A) (ha : ∀ d ∈ A, Direction d)
    (m : LeviLaw S) (h : TrivialOverlap D) (a : OverlapAction S i) :
    finiteSpace K.subtype (operators Y) ≃ₗ[ℂ] compactInvariants S i :=
  (compactSectionImage s ha m h).trans
    (LinearEquiv.ofBijective (compactRealization S i) (compactRealization_bijective a)).symm

theorem compact_sections_apply (s : CompactSections S A) (ha : ∀ d ∈ A, Direction d)
    (m : LeviLaw S) (h : TrivialOverlap D) (a : OverlapAction S i)
    (y : finiteSpace K.subtype (operators Y)) (k : K) :
    sectionTensor K X i (compact_sections s ha m h a y).val k = S.realize y k := by
  let e := LinearEquiv.ofBijective (compactRealization S i) (compactRealization_bijective a)
  exact congrArg (fun f : compactModule S ↦ f.val k)
    (e.apply_symm_apply (compactSectionImage s ha m h y))

theorem compact_sections_inverse (s : CompactSections S A) (ha : ∀ d ∈ A, Direction d)
    (m : LeviLaw S) (h : TrivialOverlap D) (a : OverlapAction S i)
    (t : compactInvariants S i) (g : G) :
    S.realize ((compact_sections s ha m h a).symm t) g =
      normalizedOperator S (D.q g) (sectionTensor K X i t.val (D.κ g)) :=
  compactSectionImage_inverse s ha m h (compactRealization S i t) g

/-- With the inverse argument, left translation has the inverse
compact Levi multiplier on the right. -/
theorem compact_sections_inverted (s : CompactSections S A) (ha : ∀ d ∈ A, Direction d)
    (m : LeviLaw S) (h : TrivialOverlap D) (a : OverlapAction S i)
    (y : finiteSpace K.subtype (operators Y))
    (q : Q) (k : K) (e : (q : G) = k) (l : K) :
    sectionTensor K X i (compact_sections s ha m h a y).val (l*k)⁻¹ =
      X.act (S.levi q⁻¹) (sectionTensor K X i (compact_sections s ha m h a y).val l⁻¹) := by
  rw [mul_inv_rev]
  exact (compactInvariants_iff _).mp (compact_sections s ha m h a y).prop
    q⁻¹ k⁻¹ (congrArg Inv.inv e) l⁻¹

end BMSZ.Theory.LeviExtension
