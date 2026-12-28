import CombUnipotent.Theory.SiegelWittGraph

/-! # The antilinear structure in compact graph coordinates -/

noncomputable section

namespace BMSZ.Theory.SiegelWitt
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} {S : ScalarSection u ψ L}
  {Q : Form ι b} {n : ℕ}

namespace Basis
variable (E : Basis u Q)

def conjugate (x : ι → ℂ) : ι → ℂ :=
  E.e.symm ⟨_,(nativeFrame u.frame.native).stable _ (E.e x).prop⟩

theorem conjugate_e (x) : (E.e (E.conjugate x)).val = R.space.J (E.e x).val := by
  rw [conjugate,E.e.apply_symm_apply]

theorem value (x) : E.conjugate x = Q.T *ᵥ star x := by
  have hx : Q.J *ᵥ E.conjugate x = star x := by
    apply duality
    intro y
    apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 from two_ne_zero)
    rw [← E.pair,E.conjugate_e,← E.metric]
    rfl
  rw [← hx,Matrix.mulVec_mulVec,Q.left,Matrix.one_mulVec]

theorem reality (v : R.V) :
    E.frame.top (R.space.J v) = Q.T *ᵥ star (E.frame.top v) ∧
    E.frame.bottom (R.space.J v) = Q.T *ᵥ star (E.frame.bottom v) := by
  obtain ⟨x,y,rfl⟩ := E.decompose v
  rw [map_add,R.space.comm,← E.conjugate_e,← E.conjugate_e,E.top,E.top,
    E.bottom,E.bottom,E.value,E.value,star_add,star_sub,Matrix.mulVec_add,Matrix.mulVec_sub]
  exact ⟨rfl,rfl⟩

include E in
theorem anti (x y : ι → ℂ) :
    Q.T *ᵥ x ⬝ᵥ star (Q.T *ᵥ y) = x ⬝ᵥ star y := by
  have hx : Q.T *ᵥ x = E.conjugate (star x) := by rw [E.value,star_star]
  have hy : Q.T *ᵥ y = E.conjugate (star y) := by rw [E.value,star_star]
  have he (v w) : R.space.h (R.space.J v) (R.space.J w) = conj (R.space.h v w) := by
    rw [ClassicalSpace.h,← R.space.comm,R.space.B_J]
    rfl
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 from two_ne_zero)
  rw [hx,hy,← E.metric,E.conjugate_e,E.conjugate_e,he,E.metric,map_mul,map_ofNat]
  change (2:ℂ) * Star.star (star x ⬝ᵥ star (star y)) = _
  simp [dotProduct,mul_comm]

include E in
theorem orthonormal : Q.Jᴴ = Q.T := by
  have h : Q.Tᴴ * Q.T = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.one_mulVec,← Matrix.mulVec_mulVec]
    apply star_injective
    apply duality
    intro x
    rw [← SiegelBlock.hermitian,E.anti]
  have he : Q.Tᴴ = Q.J := left_inv_eq_right_inv h Q.left
  rw [← he,Matrix.conjTranspose_conjTranspose]

end Basis

end BMSZ.Theory.SiegelWitt
