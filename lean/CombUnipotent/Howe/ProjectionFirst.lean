import CombUnipotent.Howe.ProjectionPoints
import CombUnipotent.Analysis.IntegralFockOrbit

/-!
# The origin belongs to the graded support of every nonzero action

Evaluation at the first nonzero level kills every degree-one
symbol, including those of constant scalar infinitesimal actions.
A vector surviving that evaluation witnesses support at zero.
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
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open Orbit.MYD _root_.ACResult

variable {V X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  (F : Layers V X) {n : ℕ} (h : F.space n = ⊥)

def firstValue : F.Gr →ₗ[ℂ] X :=
  F.lower.liftQ ((LinearMap.proj (n+1)).comp F.sections.subtype) (by
    intro z hz
    change z.val (n+1) = 0
    exact (Submodule.mem_bot ℂ).mp (h ▸ hz n))

theorem firstValue_symbol (a : Coordinate V) (w : F.Gr) :
    firstValue F h (F.symbol a w) = 0 := by
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective w
  have e := z.prop.1 n
  rw [h,Submodule.mem_bot] at e
  change F.act a (z.val n) = 0
  rw [e,map_zero]

theorem firstValue_polynomial (r : Poly V) (w : F.Gr) :
    firstValue F h (r • w) = Moment.ev 0 r • firstValue F h w := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [F.smul_eq,Moment.Symbol.scalar]
    simp [Moment.ev]
  | add a b ha hb => rw [add_smul,map_add,ha,hb,map_add,add_smul]
  | mul_X p a _ =>
    rw [mul_comm,mul_smul,F.X_smul,firstValue_symbol]
    simp [Moment.ev]

theorem first_support (step : F.space (n+1) ≠ ⊥) (h : F.space n = ⊥) :
    Moment.point (0 : Module.End ℂ V) ∈ Module.support (Poly V) F.Gr := by
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp step
  let y := F.term (n+1) ⟨x,hx⟩
  have he : firstValue F h y = x := by
    change (if n+1 = n+1 then x else 0) = x
    rw [ite_eq_left rfl]
  refine Module.mem_support_iff_exists_annihilator.mpr ⟨y,fun r hr ↦ RingHom.mem_ker.mpr ?_⟩
  have hz := (Submodule.mem_annihilator_span_singleton _ _).mp hr
  have d := firstValue_polynomial F h r y
  rw [hz,map_zero,he] at d
  exact (smul_eq_zero.mp d.symm).resolve_right hne

theorem level_support (u : ∃ n, F.space n ≠ ⊥) :
    Moment.point (0 : Module.End ℂ V) ∈ Module.support (Poly V) F.Gr := by
  have hs := Nat.find_spec u
  cases e : Nat.find u with
  | zero => rw [e,F.start] at hs; exact (hs rfl).elim
  | succ n =>
    rw [e] at hs
    exact first_support F hs (not_not.mp (Nat.find_min u (show n < Nat.find u by omega)))

end BMSZ.Theory.Paper.Howe
