import CombUnipotent.Analysis.NativeRallisDeckKernel
import CombUnipotent.Analysis.NativeRallisDeckGraded
import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionActual

/-! # The defining kernel acts by the vacuum sign on a valid graded action -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two OpenCell OpenCell.Compact Filter Topology
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open QuotientDual StarExact.Decay BMSZ.Orbit.MYD _root_.ILS
open Moment.Cycle.Stabilizer.SquareRoot
open scoped Classical

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {π : A.G →* (E →L[ℂ] E)}
  {F : Layers A.V E} {xs : DualPart}

theorem graded_sign (a : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) F)
    (hv : Cycle.Valid (shared A) (compact d.standard.line) xs a.compact)
    (hm : A.sig.kind = .M) (k : A.native.K) (hk : A.native.defining.data.rep k.val = 1)
    (hn : k.val ≠ 1) (v : F.Gr) : a.compact k v = -v := by
  obtain ⟨_,_,u,hu,b,hb⟩ := Cycle.valid_iff.mp hv
  let z := compact d.standard.line k
  have hz : (shared A).rep z = 1 := by
    exact congrArg (fun f : A.space.realGroup ↦ f.val) hk
  have hζ : (shared A).vacuum z = -1 := by
    have ht : root A.space A.sig.kind z = -1 := by
      change (if A.sig.kind = .M then d.standard.line.value k.val else (1 : ℂ)) = -1
      rw [ite_eq_left hm]
      exact d.standard.line.deck hm hk hn
    change root _ _ z⁻¹ = _
    rw [map_inv,ht,inv_neg,inv_one]
  obtain ⟨P,_,he⟩ := hb v
  have ht : b.twist z v = b.twist 1 v := by
    rw [← he,← he,hz,map_one]
  rw [b.twist_apply,hζ,neg_one_smul,map_one] at ht
  change -u z v = v at ht
  rw [← hu]
  simpa only [Function.comp_apply,neg_neg] using congrArg Neg.neg ht

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
