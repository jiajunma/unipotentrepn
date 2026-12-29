import CombUnipotent.Homogeneous.DoubleRankActual
import CombUnipotent.Homogeneous.DoubleRankEmpty
import CombUnipotent.Analysis.NativeRallisBoundaryRank

/-! # Vanishing on every test at a strict support bound -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Analysis.Symplectic RallisRange OrbitFibre
open Stabilizer.FamilyBounds hiding GroupOf

variable {A U S : ClassicalGroup} {b : Analysis.Kind} {xs ys : DualPart} {q : Signs}

open Analysis.StarExact.Decay Analysis.QuotientDual PolynomialImage
open Theory
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {π : A.G →* (E →L[ℂ] E)} {F : Layers A.V E}
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {ρ : U.G →* (Y →L[ℂ] Y)} {z : SYD.Cycle}

variable (h : Setup b xs q) (a : A.sig = start h) (u : U.sig = finish h)
variable (d : A.CoverData) (d' : U.CoverData)

/-- Every orbit key of the strict smaller source is absent at this
bound. Both lifts vanish separately on the full class for every
prescribed intermediate group and for both character choices. -/
theorem geometricTest_zero (hg : InductionStep.Genuine A.native.defining π)
    (ha : (Weak.actual d (DualPart.momentDescent xs (q.1+q.2))).has π 0)
    (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) F)
    (p : ↥(middleSignatures b xs.sum)) (δ : Bool) :
    let hs := native_source_classical (testGroup_source h a p)
    let hρ := src_covers d.standard.line (testGroup h p)
    let x := associatedClass hs hρ (DualPart.momentDescent xs (finrank ℂ A.V))
      (testAction A g.compact δ)
    standardFirst h a p x = 0 ∧ standardDouble h a u p x = 0 := by
  have hv := valid_of_actual d hg ha g
  have hz := WavefrontRow.read d _ ha g
  rw [← native_dimension h a] at hv hz
  have hd := testGroup_source h a p
  have H := associatedClass_zero (native_source_classical hd)
    (src_covers d.standard.line (testGroup h p)) (symbol_change_vacuum d hd hv) hz
  dsimp only
  rw [testAction_class d hd hv]
  simp only [H,map_zero,ite_self,and_self]

theorem geometricTest_strict (hg : InductionStep.Genuine A.native.defining π)
    (ha : (Weak.actual d (DualPart.momentDescent xs (q.1+q.2))).has π z)
    (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) F)
    (hs : Boundary.Supported d ys π)
    (he : ∃ n, (ys.drop n).sum < ((DualPart.momentDescent xs (q.1+q.2)).drop n).sum) :
    z = 0 ∧ ∀ (p : ↥(middleSignatures b xs.sum)) (δ : Bool),
      geometricTest h a u d g.compact p δ = 0 := by
  have hz := hs.zero he ha
  subst z
  refine ⟨rfl,fun p δ ↦ ?_⟩
  have e := (geometricTest_zero h a u d hg ha g p δ).2
  simp only [geometricTest,e,map_zero]

end BMSZ.Homogeneous
