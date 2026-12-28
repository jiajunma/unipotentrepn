import CombUnipotent.Theory.WavefrontFrameDensity

/-! # The logarithmic derivative of a local section of the compact quotient -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (Isotropic.middle C P)}

variable {hp : Isotropic C P} (h : TangentRegular hp N X)
  {ι κ : Type}

structure FlagVelocity (C : ClassicalSpace V) (P : Submodule ℂ V) where
  lift : realRadical C P →ₗ[ℝ] realLie C
  quotient : realRadical C P ≃ₗ[ℝ] realRadical C P
  correction : ∀ z, (lift z).val - compactLift C P (quotient z) ∈ parabolicLie C P

def FlagVelocity.jacobian (a : FlagVelocity C P) : ℝ :=
  |LinearMap.det a.quotient.toLinearMap|

theorem FlagVelocity.jacobian_pos (a : FlagVelocity C P) : 0 < a.jacobian :=
  abs_pos.mpr a.quotient.isUnit_det'.ne_zero

theorem FlagVelocity.phase (a : FlagVelocity C P) (z r : realRadical C P) :
    tracePhase (a.lift z).val r.val = radicalPhase C P (a.quotient z) r := by
  have he := parabolic_zero (a.correction z) r.prop
  rwa [map_sub,LinearMap.sub_apply,compactLift_phase,sub_eq_zero] at he

def TangentRegular.frame (a : FlagVelocity C P)
    (d : ι → realRadical C P) (v : κ → orbitTangent hp.adapted.space N) :
    ι ⊕ κ ⊕ ι → orbitTangent C X
  | .inl i => h.iso (d i,0,0)
  | .inr (.inl i) => h.iso (0,v i,0)
  | .inr (.inr i) => orbitVector C X (a.lift (d i))

theorem TangentRegular.frame_phase (a : FlagVelocity C P)
    (d : ι → realRadical C P) (v : κ → orbitTangent hp.adapted.space N) (i j : ι) :
    kirillov C X (h.frame a d v (.inr (.inr i))) (h.frame a d v (.inl j)) =
      radicalPhase C P (a.quotient (d i)) (d j) := by
  rw [TangentRegular.frame,TangentRegular.frame,kirillov_vector,h.vertical_apply,a.phase]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
