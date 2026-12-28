import CombUnipotent.Theory.SiegelOneSides

/-! # Compact spectrum and a single eigenvector per type suffice -/

noncomputable section

namespace BMSZ.Theory.SiegelOne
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

/-- The part of the compact spectrum used here is the list of simple types
and the realization of their matrix coefficients. -/
structure Spectrum (H : Columns S A₀ n) : Prop where
  classify : ∀ V, V ≤ C.primary → TypeOf L χ V → ∃ x, Antitone x ∧ H.shape x V
  occurs : ∀ x, Antitone x → ∃ V ≤ C.primary, TypeOf L χ V ∧ H.shape x V

def Weight (H : Columns S A₀ n) : Prop :=
  ∀ x, Antitone x → ∀ V, H.shape x V →
    ∃ v ∈ V, v ≠ 0 ∧ A₀.C v = (eigenvalue b x:ℂ) • v

theorem identified (H : Columns S A₀ n) {x : Fin n → ℕ}
    {W : Submodule ℂ L.X} (hv : H.shape x V) (hw : H.shape x W) : V = W := by
  have h (i) : x i ≤ ∑ r, x r :=
    Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have he := (hv _ h).trans (hw _ h).symm
  exact le_antisymm (recover S he.le) (recover S he.ge)

theorem peter (E : SiegelWitt.Basis u Q) (G : Chart S Q n) (he : G.Z = E.Z)
    (hs : Regular G) (d : G.Derivatives) (h : G.Branch C) (D : Sides S C)
    (z : Spectrum (G.columns d h)) (w : Weight (G.columns d h)) :
    (G.columns d h).PeterWeyl where
  one := D.multiplicity
  classify := z.classify
  occurs := z.occurs
  value := by
    intro x hx V hv
    obtain ⟨W,_,ht,hw⟩ := z.occurs x hx
    obtain rfl := identified _ hv hw
    obtain ⟨v,hm,hn,hv'⟩ := w x hx V hv
    exact SiegelInvariant.propagate E G he hs ht hm hn hv'

end BMSZ.Theory.SiegelOne
