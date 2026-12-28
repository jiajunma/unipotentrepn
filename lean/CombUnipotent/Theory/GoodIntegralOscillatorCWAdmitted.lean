import CombUnipotent.Theory.GoodIntegralOscillatorCWRegistry

/-! # Admissibility propagates from the prescribed scalar target -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual

open WavefrontRow.Incidence.Germs.Column
namespace Ordinary

def Admitted (R : ClassicalGroup) (A : Theory.Action R.G) : Prop :=
  Object R A ∧ Rank R (operators A)

variable (a : Object R A) (b : Admitted R B)

include a b in
theorem admitted_of_injective (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f)
    (hi : Function.Injective f) : Admitted R A := by
  refine ⟨a,fun κ hk hf ↦ ?_⟩
  obtain ⟨S,hS,hs⟩ := b.2 κ hk hf
  let T := S.comap f.toLinearMap
  let j : T →ₗ[ℂ] S := f.toLinearMap.restrict (fun _ h ↦ h)
  have hj : Function.Injective j :=
    fun _ _ h ↦ Subtype.ext (hi (congrArg (fun y : S ↦ y.val) h))
  have hj' : FiniteDimensional ℂ T := FiniteDimensional.of_injective j hj
  refine ⟨T,hj',fun x ↦ ?_⟩
  obtain ⟨v,hv⟩ := a.accepts κ hk x
  obtain ⟨w,hw,he⟩ := hs (f x)
  have := b.1.dual
  have eq : w = f v := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    change L w = (L.comp f) v
    rw [he L,hv (L.comp f)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun k ↦
      congrArg (fun z ↦ κ k * L z) (e (R.native.K.subtype k)⁻¹ x).symm
  exact ⟨v,show f v ∈ S from eq ▸ hw,hv⟩

variable {N : Submodule ℂ B.V} (c : IsClosed (N : Set B.V)) (s : Stable B N)
include b

include c in
theorem sub : Admitted R (cut B N s) :=
  admitted_of_injective (b.1.sub N c s) b N.subtypeL (fun _ _ ↦ rfl)
    (fun _ _ h ↦ Subtype.ext h)

theorem quotient : Admitted R (out B N c s) := by
  refine ⟨b.1.quotient N c s,fun κ hk hf ↦ ?_⟩
  obtain ⟨S,hS,hs⟩ := b.2 κ hk hf
  refine ⟨S.map N.mkQ,inferInstanceAs (FiniteDimensional ℂ (S.map N.mkQ)),fun x ↦ ?_⟩
  obtain ⟨y,rfl⟩ := N.mkQ_surjective x
  obtain ⟨v,hv,he⟩ := hs y
  exact ⟨N.mkQ v,⟨v,hv,rfl⟩,fun L ↦ he (L.comp N.mkQL)⟩

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
