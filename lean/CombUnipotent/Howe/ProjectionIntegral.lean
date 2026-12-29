import CombUnipotent.Howe.ProjectionTransport

/-!
# The native full-to-integral projection in the proof of JAMS 10.9

Work on the same normalized Schrödinger pair with the chosen Haar
measure and the actual left radical of the matrix integral. Nonvanishing
can come from a nonzero cycle. The comparison also applies at the zero
object without a positivity or nonvanishing hypothesis.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

variable {S A : ClassicalGroup} {Q : SchrödingerPair S A} {X : Action A.G}
  {m : Measure A.G} [m.IsHaarMeasure] (D : IntegralModel Q X m)
  [PolynormableSpace ℂ X.V]
  {C : Associated.{0} S.G} {v w : MarkedCycle}

def integralKernel : Invariant (full Q.ω (operators X)) :=
  kernel (q := D.projection) (r := operators D.left) D.projection_equivariant

omit [PolynormableSpace ℂ X.V] in
theorem integralKernel_val : (integralKernel D).val = D.projection.ker := rfl

omit [PolynormableSpace ℂ X.V] in
theorem integral_injective (hf : C.has (full Q.ω (operators X)) v)
    (hi : C.has (operators D.left) w)
    (hd : Visible (X := Q.fullObject (operators X)) C (integralKernel D))
    (le : v ≤ w) : Function.Injective D.projection := by
  have a := Q.full_casselmanWallach D.paired.left
  exact LinearMap.ker_eq_bot.mp (kernel_detected (X := Q.fullObject (operators X))
    (Y := D.left) (q := D.projection) a.chains.1 D.projection_equivariant D.projection_open
      D.projection_onto hf hi hd le)

omit [PolynormableSpace ℂ X.V] in
theorem integral_iso (hf : C.has (full Q.ω (operators X)) v)
    (hi : C.has (operators D.left) w)
    (hd : Visible (X := Q.fullObject (operators X)) C (integralKernel D))
    (le : v ≤ w) :
    D.matrix.form.ker = differences Q.ω (operators X) ∧
    ∃ l : Action.Match (Q.fullObject (operators X)) D.left, l.f = D.projection ∧
      ∀ z, l.f ((differences Q.ω (operators X)).mkQ z) = D.matrix.form.ker.mkQ z := by
  have h := D.injective_iff.mp (integral_injective D hf hi hd le)
  exact ⟨h,D.identification h,rfl,D.identifies_class h⟩

open ActualMargins

omit [PolynormableSpace ℂ X.V] in
/-- The analytic bounds are kept separate. The positive form uses
overconvergence, while the matrix estimate uses the specified exponent
at ordinary convergence, including positive correction loss. -/
theorem integral_projection (s : X.Simple) (u : Unitarizable X)
    (hs : A.sig.kind.nu A.sig.dim + A.sig.kind.extra ≤ S.sig.dim)
    (ho : Overconvergent S A (operators X) D.J)
    {μ : ℝ} (hμ : 0 < first S.sig A.sig μ) (hb : D.InputBound μ)
    (hf : C.has (full Q.ω (operators X)) v)
    (hi : C.has (operators D.left) w) (hw : w ≠ 0)
    (hd : Visible (X := Q.fullObject (operators X)) C (integralKernel D)) (le : v ≤ w) :
    let L : Pairing D.left.V D.right.V := Pairing.reduce D.matrix.form
    let J := L.comp D.projection.toLinearMap
    D.left.Simple ∧
    (∀ N : Invariant (full Q.ω (operators X)), MaximalIn (whole (full Q.ω (operators X))) N ↔
      N.val = D.projection.ker) ∧
    D.projection.ker = ⊥ ∧ (Q.fullObject (operators X)).Simple ∧
    (∃ l : Action.Match (Q.fullObject (operators X)) D.left, l.f = D.projection) ∧
    (∃ H : Positive.Form D.left.V, Positive.UnitaryForm (fun g ↦ operators D.left g) H ∧
      Positive.UnitaryForm (fun g ↦ full Q.ω (operators X) g) (transported D.projection H)) ∧
    Contragredient Q.target (full Q.ω (operators X)) (operators D.right) J ∧
    Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig μ) S.native.profile
      (full Q.ω (operators X)) J := by
  obtain ⟨hu,t,hk⟩ := positive_head D s u hs ho (Associated.nonzero hi hw)
  have hj := integral_injective D hf hi hd le
  obtain ⟨he,l,hl,_⟩ := integral_iso D hf hi hd le
  exact ⟨t,hk,LinearMap.ker_eq_bot.mpr hj,(D.full_simple_iff t).mpr he,⟨l,hl⟩,
    same_form (X := Q.fullObject (operators X)) (Y := D.left) (f := D.projection)
      D.projection_equivariant hj hu,integral_bound D hμ hb hj⟩

end BMSZ.Theory.Paper.Howe
