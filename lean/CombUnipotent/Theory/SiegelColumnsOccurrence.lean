import CombUnipotent.Theory.SiegelColumnsAlgebra
import CombUnipotent.Theory.SiegelColumnsConstant

/-! # Occurrence of the two-sided coefficient spaces in actual sections -/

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

theorem entry (i j : Fin m) : Acts (portion E S C.primary) (fun Y ↦ Y.val i j) := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨w,hw⟩ := SiegelCompact.product E S (Q.sharp (SiegelGenerator.unit j i)) v
  simp only [Q.entry] at hw
  refine ⟨w,(D.support _).mpr ?_,?_⟩
  · intro k hk
    rw [hw,(D.support _).mp hv k hk,mul_zero]
  ext Y
  change S.compact w (lift E Y) = Y.val i j * S.compact v (lift E Y)
  rw [hw,SiegelProper.image]

theorem column (x : Dominant n) : space Q x ≤ portion E S C.primary := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  have h := Acts.word (entry D) x.val (∑ i, x.val i) r 1 (constant D)
  simpa only [Pi.one_apply,mul_one] using! h

theorem occurrence (x : Dominant n) :
    SiegelRegular.orbit (space Q x) ≤ portion E S C.primary :=
  SiegelRegular.generates (column D x) (D.both D.primary)

theorem realize (l : Classification Q n) (x : Dominant n) :
    ∃ V ≤ C.primary, TypeOf L χ V ∧ portion E S V = SiegelRegular.orbit (space Q x) := by
  have he := D.onto (occurrence D x)
  refine ⟨_,inf_le_left,D.simple inf_le_left ?_,he⟩
  erw [he]
  exact ListOf.occurs l x

theorem classify (l : Classification Q n) (hv : V ≤ C.primary) (ht : TypeOf L χ V) :
    ∃ x : Dominant n, portion E S V = SiegelRegular.orbit (space Q x) := by
  apply ListOf.classification l (D.full hv ht)
  rintro _ ⟨v,_,rfl⟩
  exact D.continuous v

end BMSZ.Theory.SiegelColumns
