import CombUnipotent.Theory.SiegelWittForms

/-! # The two compact blocks preserve the two forms separately -/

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

variable (a : R.native.K)

theorem block (T : R.V →ₗ[ℂ] (ι → ℂ)) (x) :
    E.frame.block T a.val *ᵥ x = T ((rep R a.val⁻¹).val (E.e x).val) := by
  rw [SiegelGraph.Frame.block,LinearMap.toMatrix'_mulVec]
  rfl

theorem rotation (v : R.V) : R.space.L ((rep R a.val⁻¹).val v) =
    (rep R a.val⁻¹).val (R.space.L v) := (a⁻¹).prop.2 v

include E in
theorem compact (v w : R.V) :
    E.frame.top ((rep R a.val⁻¹).val v) ⬝ᵥ Q.J *ᵥ E.frame.top ((rep R a.val⁻¹).val w) =
      E.frame.top v ⬝ᵥ Q.J *ᵥ E.frame.top w ∧
    E.frame.bottom ((rep R a.val⁻¹).val v) ⬝ᵥ Q.J *ᵥ E.frame.bottom ((rep R a.val⁻¹).val w) =
      E.frame.bottom v ⬝ᵥ Q.J *ᵥ E.frame.bottom w := by
  have hu := (rep R a.val⁻¹).prop.1 v w
  have hv := (rep R a.val⁻¹).prop.1 (R.space.L v) w
  rw [E.bilinear,E.bilinear] at hu
  rw [← rotation a v,E.bilinear,E.bilinear,E.upper,E.lower,E.upper,E.lower,
    neg_dotProduct,neg_dotProduct] at hv
  constructor
  · linear_combination (hu + hv) / 2
  · linear_combination (hv - hu) / 2

theorem metric_blocks (v w : R.V) :
    E.frame.top ((rep R a.val⁻¹).val v) ⬝ᵥ star (E.frame.top ((rep R a.val⁻¹).val w)) =
      E.frame.top v ⬝ᵥ star (E.frame.top w) ∧
    E.frame.bottom ((rep R a.val⁻¹).val v) ⬝ᵥ star (E.frame.bottom ((rep R a.val⁻¹).val w)) =
      E.frame.bottom v ⬝ᵥ star (E.frame.bottom w) := by
  have hu := (rep R a.val⁻¹).prop.1 v (R.space.J w)
  have hv := (rep R a.val⁻¹).prop.1 (R.space.L v) (R.space.J w)
  rw [← (rep R a.val⁻¹).prop.2 w,E.hermitian,E.hermitian] at hu
  rw [← (rep R a.val⁻¹).prop.2 w,← rotation a v,E.hermitian,E.hermitian,E.upper,E.lower,
    E.upper,E.lower,neg_dotProduct,neg_dotProduct] at hv
  constructor
  · linear_combination (hu + hv) / 2
  · linear_combination (hv - hu) / 2

theorem top_e (x) : E.frame.top (E.e x).val = x := by
  rw [frame,LinearMap.add_apply,LinearMap.comp_apply,E.left,E.right,add_zero]

theorem bottom_e (x) : E.frame.bottom (E.e x).val = x := by
  rw [frame,LinearMap.sub_apply,LinearMap.comp_apply,E.left,E.right,sub_zero]

end Basis

end BMSZ.Theory.SiegelWitt
