import CombUnipotent.Theory.SiegelBasisModel

/-! # Transport to the isotropic plane by compact form classification -/

noncomputable section

namespace BMSZ.Theory.SiegelBasis
open BMSZ.Theory Analysis
open scoped Classical ComplexConjugate Matrix
open Module SiegelGenerator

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



theorem plane (u : F.Coordinates i) (h : m = degree b n)
    (he : R.space.ε = SiegelGenerator.sign b) (hd : R.space.d = 1)
    (hm : finrank ℂ u.frame.native.X = m) :
    Nonempty (SiegelWitt.Basis u (form h)) := by
  have hs : Orbit.Hermitian.Stable R.space.J u.frame.native.X :=
    (nativeFrame u.frame.native).stable
  let D := (ClassicalSpace.compact_adapted hs).space
  have he' : (model h).ε = D.ε := by
    change SiegelGenerator.sign b = R.space.ε * R.space.d
    rw [he,hd,mul_one]
  have hd' : (model h).d = D.d := rfl
  have hp : D.gradingSignature = (m,0) := by
    rw [ClassicalSpace.positive_signature D rfl (fun _ ↦ rfl),hm]
  obtain ⟨e,hi⟩ := (Orbit.cartan_classification he' hd').mpr ((model_signature h).trans hp.symm)
  exact ⟨hd,e,fun x y ↦ (hi.form x y).trans (model_pair h x y),
    fun x y ↦ (hi.metric x y).trans (model_metric h x y)⟩

end BMSZ.Theory.SiegelBasis
