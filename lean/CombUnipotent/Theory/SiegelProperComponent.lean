import CombUnipotent.Theory.SiegelProperGroup

/-! # Coordinates on the component of the compact graph -/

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

structure Sheet (m : ℕ) (b : Bool) {R : ClassicalGroup} (χ : R.native.K →* ℂ) : Prop where
  ordinary : b = false → χ = determinant R ∧ Odd (Fintype.card (Fin m))
  quaternion : b = true → χ = 1

abbrev First {R : ClassicalGroup} (χ : R.native.K →* ℂ) := {k : R.native.K // χ k = 1}

def lift (Y : H Q) := SiegelRotation.compact E Y.prop.1

theorem image (Y : H Q) : E.Z (lift E Y) = Y.val := SiegelRotation.image E Y.prop.1

namespace Sheet
variable (c : Sheet m b χ)
include c

theorem test (k : R.native.K) : χ k = 1 ↔ (b = false → (E.Z k).det = 1) := by
  cases b
  · rw [(c.ordinary rfl).1,SiegelTranslate.component E k]
    simp
  rw [c.quaternion rfl]
  simp

theorem inside (Y : H Q) : χ (lift E Y) = 1 :=
  (c.test E _).mpr (by rw [image]; exact Y.prop.2)

def graph (a : First χ) : H Q :=
  ⟨E.Z a.val,E.real _,(c.test E a.val).mp a.prop⟩

def representative (Y : H Q) : First χ := ⟨lift E Y,c.inside E Y⟩

theorem inverse (Y : H Q) : c.graph E (c.representative E Y) = Y :=
  Subtype.ext (image E Y)

theorem onto : Function.Surjective (c.graph E) :=
  fun Y ↦ ⟨_,c.inverse E Y⟩

end Sheet

end BMSZ.Theory.SiegelProper
