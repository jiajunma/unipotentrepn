import CombUnipotent.Analysis.IntegralCycleFamilyLowerGroups

/-! # Algebraic continuation on the lower compact group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot
namespace Lower

variable {S A : ClassicalGroup} (d : A.CoverData)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {r : A.G →* (X →L[ℂ] X)}

theorem real_source (S : ClassicalGroup) (h : A.sig.kind = .Cstar) :
    RealMatrix (src S A) (compact d.standard.line) := by
  refine ⟨src_covers d.standard.line S,fun k ↦ k.prop,continuous_pi fun a ↦ ?_,?_⟩
  · let L := LinearMap.toMatrix A.space.polarBasis A.space.polarBasis
    have h := (a.comp L.symm.toLinearMap).continuous_of_finiteDimensional.comp
      (A.native.native.continuous.comp (A.native.cover.cont.comp
        (continuous_subtypeVal (p := (· ∈ A.native.K)))))
    have hm (k : A.native.K) :
        (a.comp L.symm.toLinearMap) (A.matrix.matrix (A.native.cover.proj k.val)) =
          PolynomialImage.coords (src S A) (compact d.standard.line) k a := by
      change a (L.symm (L (A.matrix.rep (A.native.cover.proj k.val)).val.toLinearMap)) =
        a ((src S A).rep (compact d.standard.line k)).toLinearMap
      rw [LinearEquiv.symm_apply_apply]
      rfl
    simpa only [Function.comp_def,hm] using h
  · have hu : ¬ Two.unitaryGrade A.sig.kind := by rw [h]; simp [Two.unitaryGrade]
    simp only [src,vacuum,Two.exponent_zero hu,zpow_zero]
    exact continuous_const

theorem factors (S : ClassicalGroup) (h : A.sig.kind = .Cstar) :
    Factors (src S A) (compact d.standard.line) A.native.K.subtype r := by
  intro k l e x _
  have he : k = l := Subtype.ext (d.linear (by rw [h]; decide) (A.matrix.rep.injective
    (Subtype.ext e)))
  rw [he]

theorem extension (S : ClassicalGroup) (h : A.sig.kind = .Cstar)
    (hu : Layers.Admits A.dk A.native.K.subtype r)
    {F : Layers A.V X} (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑r) F)
    (he : PolynomialImage.Covariant (src S A) (compact d.standard.line)
      (A.native.paths d.finite) A.native.K.subtype r) :
    Cycle.Extends (src S A) (compact d.standard.line) g.compact :=
  graded_extension g (real_source d S h) hu (A.native.paths_linear d.finite) he (factors d S h)

end Lower

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
