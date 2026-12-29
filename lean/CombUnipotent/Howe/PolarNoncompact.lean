import CombUnipotent.Howe.PolarFamily

/-!
# Simultaneously noncompact examples

The formulas give the two actual real ranks. The analytic conclusions
hold for the full and integral towers with these same labels.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical InnerProductSpace
open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Analysis.Sharp
open scoped ComplexConjugate

open Symplectic.Two
open DualPart Counting

namespace PolarFamily
variable (r s t : ℕ)

theorem target_sign :
    (point r s t).sign = (2*(r+s)+t+1,2*(r+s)+t+1) := by
  have v := (TargetGroup (point r s t)).sig.valid
  have h := target_size (point r s t)
  rw [TargetGroup,painted_signature] at v h
  simp only [Valid,Signature.dim,target,root,orbitDim,List.sum_cons,List.sum_nil] at v h
  apply Prod.ext <;> simp only <;> omega

theorem source_rank : (SourceGroup (point r s t)).sig.rank = min r s := by
  rw [SourceGroup,← (point r s t).dual,painted_signature]
  simp [Signature.rank,source,source_sign]

theorem target_rank :
    (TargetGroup (point r s t)).sig.rank = (2*(r+s)+t+1)/2 := by
  rw [TargetGroup,painted_signature]
  simp [Signature.rank,target,target_sign]

theorem noncompact (hr : 0 < r) (hs : 0 < s) :
    ¬CompactSpace (SourceGroup (point r s t)).G ∧
    ¬CompactSpace (TargetGroup (point r s t)).G := by
  rw [(SourceGroup (point r s t)).compact_iff_rank,
    (TargetGroup (point r s t)).compact_iff_rank,source_rank,target_rank]
  omega

theorem two_noncompact (P : Choices) (hr : 0 < r) (hs : 0 < s) :
    ∃ p : Paint (rows r s t), p.kind = .Dstar ∧ p.tail.kind = .Cstar ∧
      p.sign = (2*(r+s)+t+1,2*(r+s)+t+1) ∧ p.tail.sign = (2*r,2*s) ∧
      ¬CompactSpace (SourceGroup p).G ∧ ¬CompactSpace (TargetGroup p).G ∧
      Nontrivial (row_rep P p).V ∧ (row_rep P p).Quotient (integralRep p) ∧
      (integralRep p).Simple ∧ Unitarizable (integralRep p) ∧
      Genuine (TargetGroup p).native.defining (operators (integralRep p)) ∧
      HasOrder (cover p.kind p.sign) (integralRep p) (order p) := by
  have v := noncompact r s t hr hs
  exact ⟨point r s t,target r s t,source r s t,target_sign r s t,source_sign r s t,
    v.1,v.2,dstar_two_quotient P _ (target r s t)⟩

end PolarFamily
end BMSZ.Howe.SmoothTower
