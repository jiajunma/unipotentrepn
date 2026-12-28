import CombUnipotent.Theory.SiegelCharacterClassification

/-! # The orientation twist on the native Siegel plane -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open Analysis.Symplectic.Two Diagonal.Forms
open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup}
  {D D' : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  {C : MatrixCoordinates A A₀} {C' : MatrixCoordinates U B₀} {C₀ : MatrixCoordinates R T}
  {s : Kind} {xs : DualPart} {q : Orbit.Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  (p : NativePlane C C' C₀ F k m₀ Z)

theorem involution (hs : s = .B ∨ s = .D) : p.paper.s = 1 := by
  change NativePlane.sign U = 1
  unfold NativePlane.sign
  rw [U.native.matched.eps,U.native.matched.d]
  rcases hs with hs|hs <;> simp [Analysis.Polar.Lie.sign,Analysis.Polar.Lie.diagonal,
    Analysis.Polar.Lie.grading,(F.d k).tgt,F.kind,hs,Kind.dual]

theorem native_kernel (t : p.large) :
    p.siegel.T t = 1 ↔ R.native.defining.data.rep t.val = 1 := by
  rw [← C₀.kernel]
  refine ⟨p.siegel_kernel t,fun ht ↦ ?_⟩
  let e := p.forms.planeBasis p.space (p.splitCoordinates.isometry p.space p.form)
    (p.splitCoordinates.middle p.space p.form) p.form p.size
  change Siegel.Datum.conjugate e T p.large t = 1
  apply ContinuousLinearMap.ext
  intro x
  apply e.injective
  rw [Siegel.Datum.conjugate_apply,ht]
  rfl

abbrev sign : p.large →* ℂ := orientation p.siegel p.paper

theorem natural_twist (hs : s = .B ∨ s = .D)
    {ψ : p.large →* ℂ} (hψ : p.Natural ψ) : p.Natural (ψ * sign p) := by
  refine ⟨hψ.continuous.mul (orientation_continuous p.siegel p.paper),?_,?_⟩
  · rcases hs with rfl | rfl
    · intro t
      rw [MonoidHom.mul_apply,mul_pow,show 4 = 2 * 2 from rfl,pow_mul (sign p t),
        orientation_sq,one_pow,mul_one]
      exact hψ.power t
    · intro t
      rw [MonoidHom.mul_apply,mul_pow,orientation_sq,mul_one]
      exact hψ.power t
  · intro hb t ht hn
    rw [MonoidHom.mul_apply,hψ.genuine hb t ht hn,
      orientation_kernel p.siegel p.paper ((native_kernel p t).mpr ht),mul_one]

end BMSZ.Theory.SiegelCharacter
