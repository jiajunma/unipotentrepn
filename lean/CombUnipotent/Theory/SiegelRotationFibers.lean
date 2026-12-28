import CombUnipotent.Theory.SiegelRotationOrbit

/-! # The normalized scalar character on the compact stabilizer -/

noncomputable section

namespace BMSZ.Theory.SiegelRotation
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
open SiegelWitt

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

variable (E : SiegelWitt.Basis u Q)

include E in
theorem volume (p : u.frame.native.large) (hp : p.val ∈ R.native.K) :
    ‖(plane u.frame.native).det p‖ = 1 := by
  let c : R.native.K := ⟨p.val⁻¹,R.native.K.inv_mem hp⟩
  have he : c.val = (p⁻¹).val * (1 : R.native.K).val := by
    rw [Subgroup.coe_one,mul_one]
    rfl
  have hv := (E.down c).volume
  rw [he,E.frame.product,inv_inv,Matrix.det_mul,norm_mul,(E.down 1).volume,one_mul,
    E.frame.det] at hv
  exact hv

variable (hn : Model.Normalized S n)
include hn

theorem constant (a c : R.native.K) (he : E.Z c = E.Z a) (v) :
    S.compact v c = S.compact v a := by
  let p : u.frame.native.large := ⟨c.val * a.val⁻¹,stabilizer E a c he⟩
  have hp : p.val ∈ R.native.K := R.native.K.mul_mem c.prop (R.native.K.inv_mem a.prop)
  have h := S.formula v p a
  have hx : p.val * R.native.K.subtype a = R.native.K.subtype c :=
    inv_mul_cancel_right c.val a.val
  rw [hx,S.translate,hn,volume E p hp,one_pow,Complex.ofReal_one,one_mul] at h
  exact h

theorem evaluation (a c : R.native.K) (v) :
    S.compact v (a * compact E ((E.real a).adjoint.mul (E.real c))) = S.compact v c :=
  constant E hn c _ (coset E a c) v

end BMSZ.Theory.SiegelRotation
