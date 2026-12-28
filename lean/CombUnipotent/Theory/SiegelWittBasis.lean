import CombUnipotent.Theory.SiegelBlockRows

/-! # A single metric basis of the Siegel null plane -/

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

/-- Use a weight basis of the isotropic plane, rescaled to give length
one on each of its two orthogonal projections. -/
structure Basis (u : F.Coordinates i) (Q : Form ι b) where
  hd : R.space.d = 1
  e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X
  pair : ∀ x y, R.space.B (R.space.L (e x).val) (e y).val = 2 * (x ⬝ᵥ Q.J *ᵥ y)
  metric : ∀ x y, R.space.h (e x).val (e y).val = 2 * (x ⬝ᵥ star y)

namespace Basis
variable (E : Basis u Q)

def read : R.V →ₗ[ℂ] (ι → ℂ) :=
  let D := nativeFrame u.frame.native
  E.e.symm.toLinearMap.comp (D.proj.codRestrict D.X D.proj_mem)

def frame : SiegelGraph.Frame u ι where
  basis := E.e
  top := E.read + E.read.comp R.space.L
  bottom := E.read - E.read.comp R.space.L

theorem decompose (v : R.V) :
    ∃ x y, (E.e x).val + R.space.L (E.e y).val = v := by
  obtain ⟨x,hx,_,⟨y,hy,rfl⟩,he⟩ := (nativeFrame u.frame.native).decompose v
  obtain ⟨a,ha⟩ := E.e.surjective ⟨x,hx⟩
  obtain ⟨b,hb⟩ := E.e.surjective ⟨y,hy⟩
  exact ⟨a,b,by rw [ha,hb]; exact he⟩

theorem left (x) : E.read (E.e x).val = x := by
  have he := (nativeFrame u.frame.native).proj_X (E.e x).prop
  apply E.e.injective
  change E.e (E.e.symm _) = _
  rw [E.e.apply_symm_apply]
  exact Subtype.ext he

theorem right (x) : E.read (R.space.L (E.e x).val) = 0 := by
  let D := nativeFrame u.frame.native
  have he := D.proj_Y (D.LX (E.e x).prop)
  apply E.e.injective
  change E.e (E.e.symm _) = _
  rw [E.e.apply_symm_apply,map_zero]
  exact Subtype.ext he

theorem top (x y) :
    E.frame.top ((E.e x).val + R.space.L (E.e y).val) = x+y := by
  simp only [frame,LinearMap.add_apply,LinearMap.comp_apply,map_add,E.left,E.right,
    R.space.L_sq,E.hd,one_smul,add_zero,zero_add]

theorem bottom (x y) :
    E.frame.bottom ((E.e x).val + R.space.L (E.e y).val) = x-y := by
  simp only [frame,LinearMap.sub_apply,LinearMap.comp_apply,map_add,E.left,E.right,
    R.space.L_sq,E.hd,one_smul,sub_zero,zero_sub,← sub_eq_add_neg]

theorem upper (v) : E.frame.top (R.space.L v) = E.frame.top v := by
  simp only [frame,LinearMap.add_apply,LinearMap.comp_apply,R.space.L_sq,E.hd,one_smul,add_comm]

theorem lower (v) : E.frame.bottom (R.space.L v) = - E.frame.bottom v := by
  simp only [frame,LinearMap.sub_apply,LinearMap.comp_apply,R.space.L_sq,E.hd,one_smul,neg_sub]

end Basis

end BMSZ.Theory.SiegelWitt
