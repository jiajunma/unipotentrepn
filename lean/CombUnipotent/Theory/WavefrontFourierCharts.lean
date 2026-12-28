import CombUnipotent.Theory.WavefrontFourierBlocks

/-! # The Fourier input after proving inversion and both support properties -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

theorem pairing_symmetric (x y : Chart V) : pairing x y = pairing y x := by
  unfold pairing
  rw [LinearMap.trace_mul_comm]

theorem pairing_invariant (e : V ≃ₗ[ℂ] V) (X Y : Module.End ℂ V) :
    pairing (chart (e.conj X)) (chart (e.conj Y)) = pairing (chart X) (chart Y) := by
  have h : e.conj X * e.conj Y = e.conj (X * Y) := by
    ext x
    change e (X (e.symm (e (Y (e.symm x))))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  simp only [pairing,LinearEquiv.symm_apply_apply,h,LinearMap.trace_conj']

variable {hp : Isotropic C P} {ν : Measure (Vertical C P)}
    (μ : Measure (realLie C)) (η : Measure (realBlocks hp))

/-- The single remaining Fourier assertion before any character
is introduced, with both domain measures in actual coordinates. -/
def SliceFormula (hp : Isotropic C P) (ν : Measure (Vertical C P))
    (μ : Measure (realLie C)) (η : Measure (realBlocks hp)) : Prop :=
  ∀ φ : 𝓢(Chart V,ℂ), ∃ ψ : 𝓢(Chart V,ℂ), Related hp ν φ ψ ∧
    ∀ y, Block hp y → fourier (ambientHaar η) ψ y =
      ∫ v, fourier (ambientHaar μ) φ (act y v) ∂ν

def Fourier.of_slice [μ.IsAddHaarMeasure] (h : SliceFormula hp ν μ η) : Fourier hp ν where
  dX := ambientHaar μ
  dY := ambientHaar η
  real := matrix_supported C μ
  block := blocks_supported hp η
  inversion := real_inversion μ
  restriction := h

end BMSZ.Theory.WavefrontRow.Incidence.Germs
