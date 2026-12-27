import CombUnipotent.Analysis.OpenCellClosureAction

/-! # The mixed pairing on the actual radical quotient -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
open scoped InnerProductSpace
open StarExact

variable {H D A X Y E F : Type*} [Group H]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  {π : H → D →L[ℂ] D} {σ : H → A →L[ℂ] A} {ρ : H → X →L[ℂ] X}
  {B : Pairing D A} {T : Pairing E F} {M : Pairing X Y}
  {l : E →L[ℂ] X} {r : F →L[ℂ] Y} {L : E →L[ℂ] A} {R : F →L[ℂ] D}

namespace Invariant
variable {τ : H → F →L[ℂ] F}
  (h : Invariant M r ρ τ) (t : Tests T M l.toLinearMap r.toLinearMap)
  (e : Star T ≃L[ℂ] A) (f : Star T.flip ≃L[ℂ] D)

def inclusion : A →L[ℂ] Star M := (t.inclusion l.continuous).comp e.symm.toContinuousLinearMap

def dual : Pairing D (Star M) := t.mixed.flip.comp f.symm.toLinearEquiv.toLinearMap

include h in
omit [IsUniformAddGroup D] in
theorem paired (hc : Continuous fun z : X × Y ↦ M z.1 z.2)
    (hf : ∀ g y, f (T.flip.ker.mkQ (τ g y)) = π g (f (T.flip.ker.mkQ y))) :
    QuotientDual.Paired π (h.action t) (dual t f) := by
  refine ⟨(t.continuous_mixed hc r.continuous).comp
    (continuous_snd.prodMk (f.symm.continuous.comp continuous_fst)),
    fun d hd ↦ ?_,fun u hu ↦ ?_,fun g d u ↦ ?_⟩
  · have e : f.symm d = 0 := t.mixed_right _ hd
    simpa using congrArg f e
  · apply t.mixed_left
    intro y
    have e : t.mixed u (f.symm (f y)) = 0 := hu (f y)
    rwa [f.symm_apply_apply] at e
  · obtain ⟨x,rfl⟩ := M.ker.mkQ_surjective u
    obtain ⟨y,rfl⟩ := f.surjective d
    obtain ⟨z,rfl⟩ := T.flip.ker.mkQ_surjective y
    change t.mixed _ (f.symm (f (T.flip.ker.mkQ z))) =
      t.mixed _ (f.symm (π g⁻¹ (f (T.flip.ker.mkQ z))))
    rw [← hf,f.symm_apply_apply,f.symm_apply_apply,action_mk,t.mixed_mk,t.mixed_mk]
    exact h g x z

omit [IsUniformAddGroup D] [IsUniformAddGroup A] [IsTopologicalAddGroup Y]
  [IsUniformAddGroup X] in
theorem pairing (he : ∀ x y, T x y = B (f (T.flip.ker.mkQ y)) (e (T.ker.mkQ x))) (d a) :
    dual t f d (inclusion t e a) = B d a := by
  obtain ⟨x,rfl⟩ := e.surjective a
  obtain ⟨y,rfl⟩ := f.surjective d
  obtain ⟨z,rfl⟩ := T.ker.mkQ_surjective x
  obtain ⟨w,rfl⟩ := T.flip.ker.mkQ_surjective y
  change t.mixed (t.carries.map (e.symm (e _))) (f.symm (f _)) = _
  rw [e.symm_apply_apply,f.symm_apply_apply,t.mixed_agrees,← he]
  rfl

omit [IsUniformAddGroup A] [IsUniformAddGroup X] [IsTopologicalAddGroup Y] in
theorem inclusion_mk (x) :
    inclusion t e (e (T.ker.mkQ x)) = M.ker.mkQ (l x) := by
  change t.carries.map (e.symm (e _)) = _
  rw [e.symm_apply_apply]
  rfl

end Invariant

end Closure
end BMSZ.Analysis.OpenCell
