import CombUnipotent.Theory.SiegelProperComponent

/-! # Both compact factors on the defining component -/

noncomputable section

namespace BMSZ.Theory.SiegelProper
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
open SiegelTranslate
open SiegelHighest SiegelJet
open scoped Matrix Matrix.Norms.Operator
open SiegelRegular

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ}


variable {χ : R.native.K →* ℂ} {V : Submodule ℂ L.X}
    {f g : End ℂ L.X} {C : Components L χ}

variable {S : ScalarSection u ψ L} {m n : ℕ} {Q : Form (Fin m) b}
  {A₀ : Operators C b}


variable (E : SiegelWitt.Basis u Q)

namespace Sheet
variable (c : Sheet m b χ)
include c

theorem factors (k : R.native.K) (hk : χ k = 1) :
    ∃ X Y : H Q, ∀ a, E.Z (a*k) = X.val * E.Z a * Y.val := by
  suffices ∃ t : R.native.K, (b = false →
      (positive E t).det = 1 ∧ (negative E t).det = 1) ∧ ∀ a, E.Z (a*t) = E.Z (a*k) by
    obtain ⟨t,ht,he⟩ := this
    let X : H Q := ⟨_,E.up t,fun hb ↦ (ht hb).1⟩
    let Y : H Q := ⟨_,E.down t,fun hb ↦ (ht hb).2⟩
    exact ⟨X,Y⁻¹,fun a ↦ (he a).symm.trans (SiegelTranslate.matrix E a t)⟩
  cases b
  · obtain ⟨hχ,hm⟩ := c.ordinary rfl
    rw [hχ] at hk
    obtain ⟨t,ht,ht',he⟩ := SiegelTranslate.special E k hm hk
    exact ⟨t,fun _ ↦ ⟨ht,ht'⟩,he⟩
  exact ⟨k,by simp,fun _ ↦ rfl⟩

theorem pair (X Y : H Q) :
    ∃ k, χ k = 1 ∧ ∀ a, E.Z (a*k) = X.val * E.Z a * Y.val := by
  obtain ⟨k,hk,ht⟩ := SiegelTranslate.both E X.val (Y⁻¹).val X.prop.1 (Y⁻¹).prop.1
  have he (a : R.native.K) : E.Z (a*k) = X.val * E.Z a * Y.val := by
    rw [SiegelTranslate.matrix,hk,ht,inv_val,Matrix.conjTranspose_conjTranspose]
  refine ⟨k,(c.test E _).mpr ?_,he⟩
  intro hb
  have hz := he 1
  rw [one_mul,SiegelRotation.base,mul_one] at hz
  rw [hz,Matrix.det_mul,X.prop.2 hb,Y.prop.2 hb,one_mul]

end Sheet

end BMSZ.Theory.SiegelProper
