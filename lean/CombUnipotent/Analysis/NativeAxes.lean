import CombUnipotent.Analysis.NativeTypes
import CombUnipotent.Analysis.NativeCompactMotion
import CombUnipotent.Analysis.NativeNullMotion
import CombUnipotent.Analysis.IntegralFockRealLines
import CombUnipotent.Analysis.IntegralFockNative
import CombUnipotent.Analysis.IntegralTenPrincipal

/-! # Differential operators on the two native covers -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open BMSZ.Analysis.SectionTen.Moment Fock Fock.Schrodinger
open BMSZ.ClassicalSpace MvPolynomial Module Symplectic Heisenberg
attribute [local instance] Two.model_poly

variable {S A : ClassicalGroup} (P : SchrödingerPair S A) {ι : Type} [Fintype ι]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  (C : Chart S.space A.space α β) (R : Fock.Oscillator S.space A.space β)
  (ho : LinearMap.range β = S.space.polarization A.space)

include C R ho in
theorem native_axes :
    Nonempty (WeylAlong P.model.basis (A.native.paths P.source.finite) (Symplectic.source P.ω)
      (fun u ↦ lie 0 (traceDirection A.space u).val)) ∧
    Nonempty (WeylAlong P.model.basis (S.native.paths P.target.finite) (Symplectic.target P.ω).act
      (fun u ↦ lie (traceDirection S.space u).val 0)) := by
  have hfA : Finite ↥(show A.G →* A.space.realGroup from A.native.defining.data.rep).ker :=
    A.native.finite_defining P.source.finite
  have hfS : Finite ↥(show S.G →* S.space.realGroup from S.native.defining.data.rep).ker :=
    S.native.finite_defining P.target.finite
  have hi := LinearMap.ker_eq_bot.mpr C.injective
  exact ⟨⟨WeylAlong.source_axes (Q := A.space) (η := A.native.defining.data.rep)
    R hi ho P.model.implements (A.native.axes P.source.finite)⟩,
    ⟨WeylAlong.target_axes (P := S.space) (σ := S.native.defining.data.rep)
    R hi ho P.model.implements (S.native.axes P.target.finite)⟩⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
