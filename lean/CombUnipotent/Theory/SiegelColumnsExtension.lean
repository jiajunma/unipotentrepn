import CombUnipotent.Theory.SiegelColumnsOccurrence

/-! # Extending a defining-group coefficient by zero -/

noncomputable section

namespace BMSZ.Theory.SiegelColumns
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
open SiegelProper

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

variable (S : ScalarSection u ψ L) {W : Submodule ℂ L.X}

def insertZero (c : SiegelProper.Sheet m b χ) : (H Q → ℂ) →ₗ[ℂ] (R.native.K → ℂ) where
  toFun f k := if hk : χ k = 1 then f (c.graph E ⟨k,hk⟩) else 0
  map_add' f g := by
    ext k
    by_cases hk : χ k = 1 <;> simp [hk]
  map_smul' t f := by
    ext k
    by_cases hk : χ k = 1 <;> simp [hk]

variable {E S} (D : Domain E S C n)
include D

theorem function {v : L.X} (hv : v ∈ C.primary) :
    insertZero E D.sheet (SiegelProper.restrict E S v) = read S v := by
  ext k
  change (if hk : χ k = 1 then SiegelProper.restrict E S v
    (D.sheet.graph E ⟨k,hk⟩) else 0) = S.compact v k
  by_cases hk : χ k = 1
  · rw [dite_eq_left hk,D.values]
  rw [dite_eq_right hk,(D.support v).mp hv k hk]

theorem values (hv : V ≤ C.primary) :
    (portion E S V).map (insertZero E D.sheet) = SiegelMinor.values S V := by
  apply le_antisymm
  · rintro _ ⟨_,⟨v,hm,rfl⟩,rfl⟩
    exact ⟨v,hm,(function D (hv hm)).symm⟩
  rintro _ ⟨v,hm,rfl⟩
  exact ⟨_,⟨v,hm,rfl⟩,function D (hv hm)⟩

end BMSZ.Theory.SiegelColumns
