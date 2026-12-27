import CombUnipotent.Analysis.OpenCellCompactWittClassicalPlaneSign

/-! # The four operators on the inducing plane -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace NativePlane
variable {C C' C₀} (p : NativePlane C C' C₀ F k m₀ Z)

open Siegel
abbrev datum := p.forms.planeDatum p.space (p.splitCoordinates.middle p.space p.form)

theorem axis_I : p.datum.a (false,false) = complexI p.E := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := p.E.surjective v
  rw [complexI_apply]
  apply Subtype.ext
  exact (p.enc_generator false x.val).symm

theorem axis_J : p.datum.a (true,false) = conjugationJ p.E p.J := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := p.E.surjective v
  rw [conjugationJ_apply]
  apply Subtype.ext
  exact (p.enc_generator true x.val).symm

theorem op_cancel (i x) : p.datum.a (i,true) (p.datum.a (i,false) x) = x := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext ((C.axis p.metric₁ i).symm_apply_apply x.val.ofLp.1)
    ((C'.axis p.metric₂ i).symm_apply_apply x.val.ofLp.2)

theorem inverse_I : p.datum.a (false,true) = -complexI p.E := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := p.E.surjective v
  have h := p.op_cancel false (p.E (Complex.I • x))
  rw [p.axis_I,complexI_apply,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,map_neg] at h
  change _ = -(complexI p.E (p.E x))
  rw [complexI_apply,← h,neg_neg]

theorem inverse_J : p.datum.a (true,true) = sign U • conjugationJ p.E p.J := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := p.E.surjective v
  have h := p.op_cancel true (p.E (p.J x))
  rw [p.axis_J,conjugationJ_apply,p.conj_square,map_smul,map_smul] at h
  change _ = sign U • conjugationJ p.E p.J (p.E x)
  rw [conjugationJ_apply,← h,smul_smul]
  rcases cases_sign (U := U) with h'|h' <;> simp [h']

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
