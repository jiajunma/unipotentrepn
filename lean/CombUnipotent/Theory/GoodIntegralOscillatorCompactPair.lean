import CombUnipotent.Theory.GoodIntegralOscillatorStrong

/-! # Compact representability for every lower full lift -/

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

theorem accepts (Ω : Oscillator (R.G × S.G) n) :
    Accepts R.dk R.native.K.subtype (residual Ω) {κ | Continuous κ} := by
  have := separated Ω
  let : UniformSpace (Space Ω) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Space Ω) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Space Ω) := complete Ω
  exact accepts_compact (fun x ↦ (trivial_strong Ω x).comp continuous_subtypeVal)

variable (h : Tests Q hc)

include h in
theorem compact_regular : Pair.Regular Q.R.dk (Relation.tests Q.R.native.K)
    ((action Q hc r).comp Q.R.native.K.subtype) (hermitian Q hc r) := by
  have hb := metric_of_tests Q hc h r
  rcases Q.setup.size.eq_or_lt with hk|hk
  · obtain ⟨e⟩ := SiegelCharacter.lower_line (Z Q hc) hk.symm r
    exact Pair.line _ _ e
      ⟨hb.continuous,hb.hermitian,hb.positive,fun k ↦ hb.invariant (Q.R.native.K.subtype k)⟩
  have ha := admissible_of_model ((Z Q hc).d r) ((Z Q hc).phase r)
    (problem Q hc hk r).appears (h hk r)
  intro κ hκ L
  obtain ⟨y,hy⟩ := InductionStep.represent (t := action Q hc r) hb ha
    (accepts ((Z Q hc).d r).ambient) L hκ.1 hκ.2
  refine ⟨y,fun x ↦ ?_⟩
  simp only [MonoidHom.comp_apply,map_inv]
  exact hy x

include h in
theorem compact_smoothing :
    Smoothing Q.R.dk (Relation.tests Q.R.native.K)
      (fun k w ↦ SiegelResidual.row (Z Q hc) (reverse r) (Q.R.native.K.subtype k) w)
      (bilinear Q hc r).flip :=
  (Pair.smoothing_iff (b := (action Q hc (reverse r)).comp Q.R.native.K.subtype)
    (H := hermitian Q hc (reverse r)) (conjugacy Q hc r) Q.R.dk _).mpr
    (compact_regular Q hc (reverse r) h)

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
