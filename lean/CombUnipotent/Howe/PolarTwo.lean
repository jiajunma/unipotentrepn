import CombUnipotent.Howe.PolarKind

/-!
# Two-row families

This includes every two-row D* painting, without conditions on the
signs of the symplectic member, and balanced orthogonal targets.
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

variable (P : Choices) {x y : ℕ} (p : Paint [x,y])

theorem first_zero_of_kind (h : p.kind ≠ .B) : (SourceGroup p.tail).sig.dim = 0 := by
  rw [SourceGroup,← p.tail.dual,empty_dimension,p.tail.dual,p.dual]
  cases e : p.kind <;> simp_all [Kind.dual]

theorem aligned_two_dstar (h : p.kind = .Dstar) : Aligned P p :=
  (aligned_dstar P p h).mpr (aligned_zero P p.tail (first_zero_of_kind p (by simp [h])))

theorem aligned_two_d (h : p.kind = .D) (b : p.sign.1 = p.sign.2) : Aligned P p := by
  have hd := first_zero_of_kind p (by simp [h])
  have e : imbalance (SourceGroup p.tail).sig = imbalance (TargetGroup p).sig := by
    unfold Signature.dim at hd
    rw [TargetGroup,painted_signature]
    simp only [imbalance]
    omega
  exact (aligned_orthogonal P p (.inl h) e).mpr (aligned_zero P p.tail hd)

theorem aligned_two_m (h : p.kind = .M) :
    Aligned P p ↔ AdjacentSigns p := by
  rw [aligned_symplectic P p (.inr h),
    and_iff_right (aligned_zero P p.tail (first_zero_of_kind p (by simp [h])))]

theorem aligned_two_m_off (h : p.kind = .M) (a : p.before = false)
    (b : p.tail.after = false) : Aligned P p :=
  (aligned_two_m P p h).mpr (signs_off p a b)

theorem aligned_two_b (h : p.kind = .B)
    (e : imbalance (SourceGroup p.tail).sig = imbalance (TargetGroup p).sig) :
    Aligned P p ↔ ∀ k : (SourceGroup p.tail).native.K, lineSign p.tail k.val = 1 := by
  have d : (SourceGroup p.tail).sig.dim = 1 := by
    rw [SourceGroup,← p.tail.dual,empty_dimension,p.tail.dual,p.dual,h]
    rfl
  rw [aligned_orthogonal P p (.inr (.inl h)) e,aligned_line P p.tail d]

theorem dstar_two_quotient (h : p.kind = .Dstar) :
    Nontrivial (row_rep P p).V ∧ (row_rep P p).Quotient (integralRep p) ∧
    (integralRep p).Simple ∧ Unitarizable (integralRep p) ∧
    Genuine (TargetGroup p).native.defining (operators (integralRep p)) ∧
    HasOrder (cover p.kind p.sign) (integralRep p) (order p) :=
  ⟨aligned_full_nonzero P P p (aligned_two_dstar P p h),
    aligned_quotient P P p (aligned_two_dstar P p h)⟩

end BMSZ.Howe.SmoothTower
