import CombUnipotent.Analysis.NativeRallisDilationDual

/-! # Realization of compact-finite functions in the scalar series -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

open Theory Theory.SiegelLength Theory.SiegelSeed
open scoped Matrix
namespace DilationCoordinates

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ι : Type} [Fintype ι] [DecidableEq ι]

open OscillatorChoice.Rallis
open Tube (FiniteFunction)
variable {ψ : u.frame.native.large →* ℂ} {Y Y' : Sections R}

variable (B : ScalarSection u ψ Y)

theorem section_orbit {y : Y.X} (hf : FiniteFunction (B.compact y)) :
    FiniteOrbit R.native.K.subtype Y.τ y := by
  let V := Submodule.span ℂ (Set.range fun k ↦ Y.τ (R.native.K.subtype k) y)
  let W := FineSections.orbit (B.compact y)
  have hw : FiniteDimensional ℂ W := FineSections.orbit_finite hf.finite
  have he : V ≤ W.comap B.compact.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    have h := move_formula B y z⁻¹
    rw [Subgroup.coe_inv,inv_inv] at h
    change B.compact (Y.τ z.val y) ∈ W
    rw [h]
    apply Submodule.subset_span
    refine ⟨z,ContinuousMap.ext fun x ↦ ?_⟩
    change B.compact y (x*z) = B.compact y (x*(z⁻¹)⁻¹)
    rw [inv_inv]
  let L : V →ₗ[ℂ] W := (B.compact.toLinearMap.comp V.subtype).codRestrict W
    (fun x ↦ he x.prop)
  exact FiniteDimensional.of_injective L (fun _ _ h ↦ Subtype.ext
    (B.inj (congrArg Subtype.val h)))

theorem realize_finite (f : R.native.K → ℂ) (hf : FiniteFunction f)
    (ht : ∀ m : wall u, ∀ x, f (m.val*x) = restricted ψ m * f x) :
    ∃ y : Y.X, FiniteOrbit R.native.K.subtype Y.τ y ∧ ∀ x, B.compact y x = f x := by
  let p : C(R.native.K,ℂ) := ⟨f,hf.cont⟩
  have h : p ∈ Set.range B.compact := (B.full _).mpr
    ⟨FineSections.smooth hf.finite (fun _ h ↦ h),ht⟩
  obtain ⟨y,hy⟩ := h
  exact ⟨y,section_orbit B (by rw [hy]; exact hf),fun x ↦ DFunLike.congr_fun hy x⟩

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
