import CombUnipotent.Theory.SiegelCompactRows

/-! # Two-sided compact action on the graph coordinate -/

noncomputable section

namespace BMSZ.Theory.SiegelTranslate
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
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor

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

variable (a k : R.native.K)

abbrev positive : Matrix ι ι ℂ := E.frame.block E.frame.top a.val
abbrev negative : Matrix ι ι ℂ := E.frame.block E.frame.bottom a.val

theorem top (v) : E.frame.top ((rep R a.val⁻¹).val v) =
    positive E a *ᵥ E.frame.top v := by
  obtain ⟨x,y,rfl⟩ := E.decompose v
  rw [E.top,Matrix.mulVec_add,map_add,map_add,← SiegelWitt.Basis.rotation a,E.upper]
  rw [positive,E.block,E.block]

theorem bottom (v) : E.frame.bottom ((rep R a.val⁻¹).val v) =
    negative E a *ᵥ E.frame.bottom v := by
  obtain ⟨x,y,rfl⟩ := E.decompose v
  rw [E.bottom,Matrix.mulVec_sub,map_add,map_add,← SiegelWitt.Basis.rotation a,E.lower,
    ← sub_eq_add_neg]
  rw [negative,E.block,E.block]

theorem positive_mul : positive E (a*k) = positive E k * positive E a := by
  apply Matrix.ext_of_mulVec_single
  intro j
  unfold positive
  rw [← Matrix.mulVec_mulVec,E.block,E.block a,
    Subgroup.coe_mul,mul_inv_rev,map_mul]
  exact top E k _

theorem negative_mul : negative E (a*k) = negative E k * negative E a := by
  apply Matrix.ext_of_mulVec_single
  intro j
  unfold negative
  rw [← Matrix.mulVec_mulVec,E.block,E.block a,
    Subgroup.coe_mul,mul_inv_rev,map_mul]
  exact bottom E k _

theorem matrix : E.Z (a*k) = positive E k * E.Z a * (negative E k)ᴴ := by
  change positive E (a*k) * (negative E (a*k))ᴴ = _
  rw [positive_mul,negative_mul,Matrix.conjTranspose_mul,SiegelWitt.Basis.Z]
  simp only [positive,negative,mul_assoc]

def transport (T : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (positive E k)ᴴ * T * negative E k

theorem coordinate (T : Matrix ι ι ℂ) :
    Q.coordinate (E.Z (a*k)) T = Q.coordinate (E.Z a) (transport E k T) := by
  rw [Form.coordinate,Form.coordinate,(E.real (a*k)).compatible,(E.real a).compatible,
    matrix,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul,transport,mul_assoc (negative E k),Matrix.trace_mul_comm]
  simp only [positive,negative,mul_assoc]

end BMSZ.Theory.SiegelTranslate
