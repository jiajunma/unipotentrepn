import CombUnipotent.LeviExtension.CompactModelFactor
import CombUnipotent.LeviExtension.CompactModelRestriction
import CombUnipotent.LeviExtension.CompactModelModulus

/-! # The compact-finite image on the normalized section space -/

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

theorem compactInclusion_surjective
    (s : CompactSections S A) (ha : ∀ d ∈ A, Direction d)
    (m : LeviLaw S) (h : TrivialOverlap D) :
    Function.Surjective (compactInclusion S h) := by
  intro f
  obtain ⟨y,hy,_⟩ := compact_restrict s m h f.prop.2
    (compactCoefficients_smooth ha f.prop.1)
  have e : compactRestriction S y = f.val := funext hy
  refine ⟨⟨y,(compactRestriction_iff S y).mp ?_⟩,Subtype.ext e⟩
  rw [e]
  exact f.prop.1

/-- In the compact picture the image is exactly the vector-valued
representative functions satisfying the compact Levi transformation law. -/
def compactSectionImage (s : CompactSections S A) (ha : ∀ d ∈ A, Direction d)
    (m : LeviLaw S) (h : TrivialOverlap D) :
    finiteSpace K.subtype (operators Y) ≃ₗ[ℂ] compactModule S :=
  LinearEquiv.ofBijective _ ⟨compactInclusion_injective S h,
    compactInclusion_surjective s ha m h⟩

theorem compactSectionImage_apply (s : CompactSections S A) (ha : ∀ d ∈ A, Direction d)
    (m : LeviLaw S) (h : TrivialOverlap D) (y : finiteSpace K.subtype (operators Y)) (k : K) :
    (compactSectionImage s ha m h y).val k = S.realize y k := rfl

theorem compactSectionImage_inverse (s : CompactSections S A) (ha : ∀ d ∈ A, Direction d)
    (m : LeviLaw S) (h : TrivialOverlap D) (f : compactModule S) (g : G) :
    S.realize ((compactSectionImage s ha m h).symm f) g =
      normalizedOperator S (D.q g) (f.val (D.κ g)) := by
  rw [S.decompose]
  have e := (compactSectionImage s ha m h).apply_symm_apply f
  exact congrArg (normalizedOperator S (D.q g))
    (congrArg (fun r : compactModule S ↦ r.val (D.κ g)) e)

end BMSZ.Theory.LeviExtension
