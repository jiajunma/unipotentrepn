import CombUnipotent.Annihilator.BorelLength

/-! # Labelling a simple interval by its actual highest quotient -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D}
variable {X : Type} [AddCommGroup X] [Module ℂ X] [Module D.U X] [tower : IsScalarTower ℂ D.U X]

namespace Flag.Roots
variable (R : B.Roots)
variable {U V : Submodule D.U X}

theorem interval_quotient (hf : B.LocallyFinite (differentiated D.U X)) (h : U ⋖ V) :
    ∃ μ, R.IsSimpleQuotient μ (differentiated D.U (V ⧸ U.comap V.subtype)) := by
  let N := U.comap V.subtype
  let M := differentiated D.U (V ⧸ N)
  have : IsSimpleModule D.U (V ⧸ N) := (covBy_iff_quot_is_simple h.le).mp h
  have hs : M.Simple := simple_differentiated D.U (V ⧸ N)
  obtain ⟨μ,x,hx,hn,hr⟩ := R.highest_interval (tower := tower) hf h.lt
  let v : V := ⟨x,hx⟩
  have hv : N.mkQ v ≠ 0 := fun e ↦ hn ((Submodule.Quotient.mk_eq_zero N).mp e)
  refine ⟨μ,hs,N.mkQ v,hv,?_,PBW.generates hs hv⟩
  intro a ha
  have hz : a • U.mkQ x = 0 := hr ha
  rw [← U.mkQ.map_smul] at hz
  change a • N.mkQ v = 0
  rw [← N.mkQ.map_smul]
  exact (Submodule.Quotient.mk_eq_zero N).mpr ((Submodule.Quotient.mk_eq_zero U).mp hz)

include R in
theorem labelled_layer {I : Type} (Y : HighestLabels B I)
    (hf : B.LocallyFinite (differentiated D.U X)) (h : U ⋖ V) :
    ∃ i, Nonempty (Factor (differentiated D.U X) (Y.obj i)
      (U.restrictScalars ℂ) (V.restrictScalars ℂ)) := by
  let N := U.comap V.subtype
  obtain ⟨μ,hμ⟩ := R.interval_quotient (tower := tower) hf h
  obtain ⟨i,e,he⟩ := Y.exhaustive _ (R.simple_belongs hμ) hμ.1
  let q : V →ₗ[ℂ] (V ⧸ N) := N.mkQ.restrictScalars ℂ
  let p : V →ₗ[ℂ] (Y.obj i).V := e.toLinearMap.comp q
  have hp : Function.Surjective p := e.surjective.comp N.mkQ_surjective
  refine ⟨i,⟨⟨fun a x ↦ V.smul_mem a x.prop,p,hp,?_,?_⟩⟩⟩
  · intro v
    change e (N.mkQ v) = 0 ↔ v ∈ N
    exact (map_eq_zero_iff e e.injective).trans (Submodule.Quotient.mk_eq_zero N)
  intro a v
  change e (N.mkQ (a • (show V from v))) = _
  rw [N.mkQ.map_smul]
  exact he _ _

end Flag.Roots
end BMSZ.Counting.Continuation.AV
