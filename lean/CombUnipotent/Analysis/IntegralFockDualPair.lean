import CombUnipotent.Analysis.IntegralFockQuantization

/-! # Commuting Lie operators for the classical dual pair -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module MvPolynomial Finset
open scoped Classical TensorProduct

variable {ι : Type*}

open BMSZ.ClassicalSpace
open Complex (I)
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}

variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] [Fintype ι]
  (hd : P.IsHoweDual Q) (ho : LinearMap.range β = P.polarization Q)

omit [FiniteDimensional ℂ V] in
theorem lie_mem (hd : P.IsHoweDual Q) {X : Module.End ℂ W} {Y : Module.End ℂ V}
    (hx : X ∈ P.g) (hy : Y ∈ Q.g) : lie X Y ∈ (P.howeSpace Q hd).g := by
  intro f g
  change P.homB Q (lie X Y f) g + P.homB Q f (lie X Y g) = 0
  rw [lie_symmetric_g hd hx hy f g,P.homB_swap Q hd,neg_add_cancel]

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] in
theorem lie_commute (X : Module.End ℂ W) (Y : Module.End ℂ V) :
    Commute (lie X 0) (lie 0 Y) := by
  show _ * _ = _ * _
  ext f x
  simp [lie_apply]

namespace Oscillator

variable (R : Oscillator P Q β)

def derived (R : Oscillator P Q β) (hd : P.IsHoweDual Q)
    (X : Module.End ℂ W) (Y : Module.End ℂ V) : Module.End ℂ (Pol ι) :=
  Quantization.quantize (P.howeSpace Q hd) R.op (lie X Y)

include ho

omit [FiniteDimensional ℂ V] in
theorem ccr : Quantization.CCR (P.howeSpace Q hd) R.op :=
  fun x y ↦ LinearMap.ext fun p ↦ R.bracket hd ho x y p

theorem derived_covariance {X : Module.End ℂ W} {Y : Module.End ℂ V}
    (hx : X ∈ P.g) (hy : Y ∈ Q.g) :
    R.Intertwines (R.derived hd X Y) X Y :=
  fun f p ↦ DFunLike.congr_fun ((R.ccr hd ho).covariance rfl (lie_mem hd hx hy) f) p

theorem derived_commute {X : Module.End ℂ W} {Y : Module.End ℂ V}
    (hx : X ∈ P.g) : Commute (R.derived hd X 0) (R.derived hd 0 Y) :=
  (R.ccr hd ho).commute rfl (lie_mem hd hx Q.g.zero_mem) (lie_commute X Y)

end Oscillator
end BMSZ.Analysis.SectionTen.Moment.Fock
