import CombUnipotent.Theory.FineStageBlocks
import CombUnipotent.Theory.SectionSplitData

/-! # The real principal-series compact picture from its two induction stages -/

noncomputable section

namespace BMSZ.Theory.FineStage
open Analysis.OpenCell.Compact
open FineExterior (Picture RightFinite)
open scoped Classical

open BMSZ.Orbit
open GoodUnitary (Slots)
open GLUnitary (standard project)
open GLPrincipal (Factors upper)
open FineMatrix (Frame Model)
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ} {b : DualPart}
variable (D : Model C G) (F : Frame C n) (e : Fin n ≃ Slots b)
variable {W : Subgroup (Factors b)}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace D.compact]
    {φ : upper b →* ℂ} {X : Action (Factors b)} {Y : Action G}
    (P : GLUnitary.FromCharacter (upper b) φ X)
    (ζ : D.parabolic F e →* ℂ)

open FineSections (toParabolic)

/-- Character of the refined flag on its compact intersection. -/
def fullValue (φ : upper b →* ℂ) (k : FineRefine.intersection D F e) : ℂ :=
  ζ (toParabolic _ _ (FineRefine.into D F e k)) *
    φ (FineRefine.factors D F e (toParabolic _ _ k))

theorem compact_intersection (hc : D.Coefficients) :
    CompactSpace ↥((D.parabolic F e).comap D.compact.subtype) :=
  isCompact_iff_compactSpace.mp
    ((D.parabolic_closed F e hc).preimage continuous_subtypeVal).isCompact

/-- Compose the two actual section models. The outer compact character is
allowed to be genuine. -/
def principal (hc : D.Coefficients)
    (hw : StandardCompact P.K) (hδ : Continuous P.split.δ)
    (hφ : Continuous φ) (hp : FineSections.Global P) (hz : Continuous ζ)
    (R : Vector D.compact.subtype ((D.parabolic F e).comap D.compact.subtype).subtype
      ((FineRefine.blocks D F e).comp (toParabolic _ _)) (ζ.comp (toParabolic _ _)) X Y) :
    Picture D.compact.subtype (FineRefine.intersection D F e).subtype
      (fullValue D F e ζ φ) Y := by
  letI := compact_intersection D F e hc
  let j := toParabolic (D.parabolic F e) D.compact
  have hj : Continuous (ζ.comp j) :=
    hz.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
  exact (square D F e hw).compose (β := φ.comp (toParabolic _ _))
    (FineSections.globalPicture P (FineSections.upper_closed b) hδ hφ hp) R
    continuous_subtypeVal (quotient_continuous D F e hw hc) hj

end BMSZ.Theory.FineStage
