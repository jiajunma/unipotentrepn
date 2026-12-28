import CombUnipotent.Theory.SiegelGraphMotion

/-! # The isotropic frame and its two coordinate blocks -/

noncomputable section

namespace BMSZ.Theory.SiegelGraph
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator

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

open SiegelLength

/-- A basis of the actual isotropic plane and the two linear coordinates
in which its compact translates are graphs. -/
structure Frame (u : F.Coordinates i) (ι : Type) where
  basis : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X
  top : R.V →ₗ[ℂ] (ι → ℂ)
  bottom : R.V →ₗ[ℂ] (ι → ℂ)

namespace Frame
variable (E : Frame u ι)

def block (T : R.V →ₗ[ℂ] (ι → ℂ)) (g : R.G) :=
  LinearMap.toMatrix' (T.comp ((rep R g⁻¹).val.toLinearMap.comp
    (u.frame.native.X.subtype.comp E.basis.toLinearMap)))

theorem entry (T : R.V →ₗ[ℂ] (ι → ℂ)) (g : R.G) (r j : ι) :
    E.block T g r j = T ((rep R g⁻¹).val (E.basis (Pi.single j 1)).val) r := by
  rw [block,LinearMap.toMatrix'_apply]
  rfl

def action (p : u.frame.native.large) :=
  LinearMap.toMatrix' (E.basis.symm.toLinearMap.comp
    (((plane u.frame.native).frame.block
      (((plane u.frame.native).stabilizes _).mp p.prop)).comp E.basis.toLinearMap))

theorem det (p : u.frame.native.large) : (E.action p).det = (plane u.frame.native).det p := by
  rw [action,LinearMap.det_toMatrix']
  exact (LinearMap.det_conj _ E.basis.symm).trans ((plane u.frame.native).determinant p)

theorem product (T : R.V →ₗ[ℂ] (ι → ℂ)) (p : u.frame.native.large) (a : R.G) :
    E.block T (p.val * a) = E.block T a * E.action p⁻¹ := by
  rw [block,block,action,← LinearMap.toMatrix'_comp]
  congr 1
  apply LinearMap.ext
  intro v
  let W : Module.End ℂ u.frame.native.X := (plane u.frame.native).frame.block
    (((plane u.frame.native).stabilizes _).mp (p⁻¹).prop)
  change T ((rep R (p.val * a)⁻¹).val (E.basis v).val) =
    T ((rep R a⁻¹).val (E.basis (E.basis.symm (W (E.basis v)))).val)
  rw [mul_inv_rev,map_mul,LinearEquiv.apply_symm_apply]
  rfl

end Frame

end BMSZ.Theory.SiegelGraph
