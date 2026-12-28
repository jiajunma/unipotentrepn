import CombUnipotent.Theory.GoodIntegralOscillatorFiniteDual

/-! # Concrete smooth dual tests on the lower pair and the projection of the scalar series -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}
open RootDensity ActualMargins
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open ClassicalGroup.Family

namespace LowerFamily

open ClassicalGroup.Family.SiegelFactors

variable (Q : SiegelProblem) (hc : Q.s = .Cstar)
open SiegelResidual (reverse)
variable (r : Lower Q.xs)
open Rallis.Opposite
open SiegelResidual SiegelFrobenius

variable (h : Tests Q hc)
  (hr : Relation.ClosedProjections (SiegelResidual.factor Q.factors).τ (Z Q hc).action)

include h in
theorem finite_regular : Regular Q hc r (Relation.Kernel.functions Q.R) := by
  let Ω := ((Z Q hc).d r).ambient
  let : UniformSpace (Space Ω) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Space Ω) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Space Ω) := complete Ω
  have : BaireSpace (Space Ω) := frechet_baire _
  exact Relation.Kernel.regular (residual Ω) (trivial_strong Ω)
    (compact_regular Q hc r h)

def finite_dual : SmoothDual (Z Q hc) r (Relation.Kernel.functions Q.R) :=
  duality Q hc r _ h (fun _ j ↦ finite_regular Q hc j h)

variable {L : Sections Q.R} (B : Dual Q.factors L)
  (e : Image Q.factors (Z Q hc) B (reverse r))

include hr in
theorem finite_projection :
    Nonempty (Projection Q.factors (Z Q hc) B r (finite_dual Q hc r h) e) := by
  obtain ⟨p,hp,he⟩ := integral_map Q hc r h hr B e
  exact ⟨p,hp,he⟩

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
