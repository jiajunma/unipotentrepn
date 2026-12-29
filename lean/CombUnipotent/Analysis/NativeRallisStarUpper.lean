import CombUnipotent.Analysis.NativeRallisStarDensity
import CombUnipotent.Analysis.NativeRallisStarUnitary

/-! # The upper sum as the closure of a scalar intertwiner image -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

namespace ScalarAdjoint
variable {R : ClassicalGroup}

variable (P : SiegelProblem) (hc : P.s = .Cstar) (u : ∀ i, Copy P.factors i)
    {Z : Sections P.R} (B : Dual P.factors Z)

include hc in
set_option maxHeartbeats 580000 in
theorem upper_transpose :
    let f := SiegelResidual.upper P.factors u
    ∃ (H : Positive.Form (∀ i, P.family.space i)) (p : Z.X →L[ℂ] (∀ i, P.family.space i)),
      UnitaryForm (fun g ↦ CW.upperAction P.family g) H ∧ DenseRange p ∧
      (∀ x y, H x (p y) =
        ∫ a, B.compact y a * conj ((SiegelResidual.chart P.factors).compact (f x) a) ∂P.R.dk) ∧
      ∀ g y, p (Z.τ g y) = CW.upperAction P.family g (p y) := by
  intro f
  let S := SiegelResidual.chart P.factors
  let T := returnChart S
  have hi : Function.Injective f :=
    (SiegelResidual.first_injective P.factors hc).comp (Exact.joint_injective P u)
  have he := SiegelResidual.upper_equivariant P.factors u
  obtain ⟨H,hH⟩ := upper_unitary P hc u
  have a := CW.upper_module P.family
  have b := CW.factor_module P.factors
  have hm := Ordinary.pull a b (CW.scalar_rank S b) f he hi
  have hψ := P.factors.natural (first P.s)
  obtain ⟨_,hv⟩ := P.supported
  have hp := DilationCoordinates.concentrates_reciprocal P.setup hv hψ B
  have hψ' := hψ.continuous.comp continuous_inv
  have hr (t : P.factors.chart.frame.native.large) :
      conj (P.factors.chart.frame.native.char (reciprocal (SiegelResidual.dual P.factors)) t) =
        P.factors.chart.frame.native.char (reciprocal (SiegelResidual.dual P.factors)) t := by
    rw [SiegelResidual.dual,DilationCoordinates.double_reciprocal,
      SiegelCharacter.quaternion_char _ P.setup hv hψ (.inl hc),Complex.conj_ofReal]
  obtain ⟨p,hq,he'⟩ := transpose B T hH a hm (upper_growth P) hp hψ' hr f he
  have heq : Set.range B.compact = Set.range T.compact :=
    same_compact B T hψ' (fun t ↦ SiegelCharacter.scalar_inverse_is_real _
      (SiegelCharacter.quaternion_real _ (.inl hc) hψ t))
  exact ⟨H,p,hH,dense B T hH a hm heq f hi p hq he',hq,he'⟩

end ScalarAdjoint
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
