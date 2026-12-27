import CombUnipotent.Analysis.QuaternionDoubledEndpoint
import CombUnipotent.Analysis.QuaternionFourHCBound
import CombUnipotent.Analysis.QuaternionPairException
import CombUnipotent.Analysis.ActualMarginsSplit

/-! # The two failed tests of Proposition 7.4 on the actual groups -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model
open Heisenberg MeasureTheory QuaternionicBoundary QuotientDual

namespace QMat

theorem first_failure :
    ∃ (p q : Seminorm ℂ (CompletedTensor ℂ (Model 8))) (c : ℝ)
      (I : MatrixIntegral dh Positive.Rallis.trivialCoeff (fun h ↦ pairOsc.coeff (1,h)) p q c), 0 < c ∧
      Sharp (pairOsc.move.target pairOsc.move_laws) I (geometry .symplectic)
        2 (-1) (sp.xi (dk .symplectic)) ∧
      ¬ Convergent (geometry .symplectic) 2 3 4 (sp.xi (dk .symplectic))
        ((pairOsc.move.target pairOsc.move_laws).onQuotient I) (Pairing.reduce I.form) := by
  obtain ⟨p,q,c,I,hc,h⟩ := first_sharp
  refine ⟨p,q,c,I,hc,h,?_⟩
  rw [convergent_iff h.1]
  norm_num

end QMat

namespace Doubled

theorem second_failure :
    ∃ (p q : Seminorm ℂ Lift) (c : ℝ) (I : Integral p q c), 0 < c ∧
      Sharp target I geometry 2 (-3) QFour.xi ∧
      ¬ ConvergentPair outsideGeometry geometry 2 4 outsideXi QFour.xi
        (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (LinearMap.mul ℂ ℂ)
          (target.onQuotient I) (Pairing.reduce I.form) :=
  full_wall QFour.xi_lower QFour.xi_wall


theorem source_greatest :
    IsGreatest {μ : ℝ | Bounded outsideGeometry 2 μ outsideXi
      (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (LinearMap.mul ℂ ℂ)} (-1) := by
  constructor
  · refine ⟨fun _ ↦ 1,normSeminorm ℂ ℂ,normSeminorm ℂ ℂ,fun _ ↦ one_pos,?_,
      continuous_norm,continuous_norm,Positive.Rallis.trivial_bound⟩
    exact (RadialPolynomial.definition_6_5 _ (fun a ↦ (QMat.orthHC.pos a).le) _).mpr
      ⟨fun _ ↦ 1,trivial_input QMat.orthHC,fun _ ↦ le_rfl⟩
  · intro μ hμ
    obtain ⟨p,q,c,I,_,h,hn⟩ := second_failure.{0}
    by_contra! he
    exact hn ⟨μ,-3,by linarith,hμ,h.1.1⟩

theorem printed_input :
    ActualMargins.Split QuaternionicBoundary.middle outside outside 0 ∧
    2 * QuaternionicBoundary.middle.kind.nu QuaternionicBoundary.middle.dim < (outside.dim : ℝ) + outside.dim ∧
    (-(0:ℝ)-3 < -1 ∧ ¬ (-(0:ℝ)-1 < -1)) ∧
    Convergent outsideGeometry 2 1 4 outsideXi
      (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (LinearMap.mul ℂ ℂ) ∧
    Convergent (QMat.geometry .symplectic) 2 3 (4+4) (QMat.sp.xi (QMat.dk .symplectic))
      (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (LinearMap.mul ℂ ℂ) := by
  refine ⟨⟨by decide,rfl,rfl,rfl,rfl,rfl⟩,?_,by norm_num,
    ⟨-1,by norm_num,source_greatest.1⟩,-3,by norm_num,fun _ ↦ 1,
      normSeminorm ℂ ℂ,normSeminorm ℂ ℂ,fun _ ↦ one_pos,?_,
      continuous_norm,continuous_norm,Positive.Rallis.trivial_bound⟩
  · norm_num [QuaternionicBoundary.middle,outside,RootDensity.Signature.dim,Kind.nu]
  · exact (RadialPolynomial.definition_6_5 _ (fun a ↦ (QMat.spHC.pos a).le) _).mpr
      ⟨fun _ ↦ 1,trivial_bounded (by norm_num) (by norm_num) QMat.spHC,fun _ ↦ le_rfl⟩

end Doubled

end BMSZ.Analysis.Principal.Model
