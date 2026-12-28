import CombUnipotent.Theory.SiegelRotationRight

/-! # The fibers of the compact graph map -/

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

variable (a c : R.native.K)

theorem graph (x) : E.frame.top ((rep R a.val⁻¹).val (E.e x).val) =
    E.Z a *ᵥ E.frame.bottom ((rep R a.val⁻¹).val (E.e x).val) := by
  rw [← E.block,← E.block,E.graph,Matrix.mulVec_mulVec]

theorem same (he : E.Z c = E.Z a) (x) : ∃ y,
    (rep R a.val⁻¹).val (E.e x).val = (rep R c.val⁻¹).val (E.e y).val := by
  let V := E.frame.block E.frame.bottom c.val
  let y := Vᴴ *ᵥ E.frame.bottom ((rep R a.val⁻¹).val (E.e x).val)
  have hu : V * Vᴴ = 1 := mul_eq_one_comm.mp (E.down c).unitary
  have hb : E.frame.bottom ((rep R a.val⁻¹).val (E.e x).val) =
      E.frame.bottom ((rep R c.val⁻¹).val (E.e y).val) := by
    rw [← E.block c]
    change _ = V *ᵥ Vᴴ *ᵥ _
    rw [Matrix.mulVec_mulVec,hu,Matrix.one_mulVec]
  refine ⟨y,ext E ?_ hb⟩
  rw [graph,graph,he,hb]

theorem stabilizer (he : E.Z c = E.Z a) :
    (c.val * a.val⁻¹) ∈ u.frame.native.large := by
  apply (u.frame.native.parabolic _).mpr
  intro v hv
  obtain ⟨x,hx⟩ := E.e.surjective ⟨v,hv⟩
  have hv' : v = (E.e x).val := congrArg Subtype.val hx.symm
  obtain ⟨y,hy⟩ := same E a c he x
  rw [hv',map_mul]
  change (rep R c.val).val ((rep R a.val⁻¹).val (E.e x).val) ∈ _
  rw [hy,map_inv]
  change (rep R c.val).val ((rep R c.val).val.symm _) ∈ _
  rw [LinearEquiv.apply_symm_apply]
  exact (E.e y).prop

theorem invariant (p : u.frame.native.large.comap R.native.K.subtype) : E.Z (p.val * a) = E.Z a := by
  let t : u.frame.native.large := ⟨p.val.val,p.prop⟩
  have he : (p.val * a).val = t.val * a.val := rfl
  have hm := E.graph (p.val*a)
  rw [he,E.frame.product,E.frame.product,E.graph,mul_assoc] at hm
  have ht : E.frame.block E.frame.bottom a.val * E.frame.action t⁻¹ =
      E.frame.block E.frame.bottom (p.val*a).val := by rw [he,E.frame.product]
  rw [ht] at hm
  have hb := congrArg (· * (E.frame.block E.frame.bottom (p.val*a).val)ᴴ) hm
  simp only [mul_assoc,mul_eq_one_comm.mp (E.down (p.val*a)).unitary,mul_one] at hb
  exact hb.symm

end BMSZ.Theory.SiegelRotation
