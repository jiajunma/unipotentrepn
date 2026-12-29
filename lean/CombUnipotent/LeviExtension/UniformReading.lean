import CombUnipotent.LeviExtension.RankedFinite
import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionTransfer
import CombUnipotent.Analysis.IntegralCycleFamilyAdjoint

/-! # Independence of the target filtration -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual
open Module Orbit Orbit.SYD Moment
open scoped Classical
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Moment.Cycle.Stabilizer.FamilyBounds OrbitFibre

variable {U : ClassicalGroup} (d : U.CoverData) (xs : DualPart)
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
  [PolynormableSpace ℂ Y] [CompleteSpace Y] [T2Space Y] [FirstCountableTopology Y]
  {r : U.G →* (Y →L[ℂ] Y)} {a : SYD.Cycle}

/-- Every good filtration gives the same rank reading, even when
the upper bound is strict and the reading is zero. -/
theorem same_section_reading (hg : InductionStep.Genuine U.native.defining r)
    (hs : ∀ y, Continuous fun g ↦ r g y) (ha : (Weak.actual d xs).has r a)
    {G : Layers U.V Y} (hG : Layers.Good (U.native.paths d.finite) U.native.K.subtype r G) :
    (Moment.Cycle.orbitRanks U.space xs).reads G.Gr a := by
  have : SeparatingDual ℂ Y := Moment.separating
  have rv := Weak.rank_of_actual d xs ha
  obtain ⟨F,hF,_,hn,_⟩ := rv
  obtain ⟨n,h⟩ := Layers.compare_nilpotent (hG.act_eq hF) hn hG hF
  have := Polarized.graded_noetherian hG
  let O := Moment.Cycle.orbitRanks U.space xs
  have vw : O.reads G.Gr (O.weak G.Gr n) := by
    refine ⟨n,h,?_,rfl⟩
    intro j _
    have : Module.Finite (Poly U.V) (power G.Gr O.ideal j) :=
      Module.Finite.of_fg (IsNoetherian.noetherian _)
    infer_instance
  have eq := Weak.ranks_unique d xs hg (Weak.adjoint d hs) hs
    (Weak.rank_of_actual d xs ha) (v := O.weak G.Gr n) ⟨G,hG,vw⟩
  exact eq.symm ▸ vw

end BMSZ.Theory.LeviExtension
