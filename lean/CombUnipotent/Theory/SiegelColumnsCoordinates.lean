import CombUnipotent.Theory.SiegelColumnsExtension

/-! # Translations of masked coefficients in graph coordinates -/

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

variable {E S} (D : Domain E S C n)
include D

variable (G : Chart S Q n) (he : G.Z = E.Z)
include he

theorem coordinate (k : R.native.K) (hk : χ k = 1)
    (X Y : H Q) (ht : ∀ a, E.Z (a*k) = X.val * E.Z a * Y.val)
    (x : Fin n → ℕ) (N : ℕ) (r : Rows m) :
    (fun a ↦ SiegelComponent.mask χ (a*k) * SiegelMinor.word (G.extend (a*k)) r x N) =
      insertZero E D.sheet (SiegelRegular.left X (SiegelRegular.right Y (coefficient Q x N r))) := by
  let f := SiegelRegular.left X (SiegelRegular.right Y (coefficient Q x N r))
  ext a
  change _ = if ha : χ a = 1 then f (D.sheet.graph E ⟨a,ha⟩) else 0
  rw [SiegelComponent.mask,map_mul χ,hk,mul_one]
  by_cases ha : χ a = 1
  · rw [dite_eq_left ha,ha]
    have hu : G.extend (a*k) = extend (X * D.sheet.graph E ⟨a,ha⟩ * Y) := by
      rw [Chart.extend,extend,he,ht,mul_val,mul_val]
      rfl
    rw [hu,show ((1:ℂ) + 1) / 2 = 1 by norm_num,one_mul]
    rfl
  rw [dite_eq_right ha,(sq_eq_one_iff.mp (square D a)).resolve_left ha,
    add_neg_cancel,zero_div,zero_mul]

end BMSZ.Theory.SiegelColumns
