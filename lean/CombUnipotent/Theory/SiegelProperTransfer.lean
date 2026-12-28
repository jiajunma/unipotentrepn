import CombUnipotent.Theory.SiegelProperMotion

/-! # Subspaces and finite dimension on a component -/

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

variable (S : ScalarSection u ψ L) {W : Submodule ℂ L.X}

namespace Domain
variable {E S} (D : Domain E S C n)
include D

variable {T : Submodule ℂ (H Q → ℂ)}

def pull (_D : Domain E S C n) (T : Submodule ℂ (H Q → ℂ)) := C.primary ⊓ T.comap (restrict E S)

theorem onto (h : T ≤ portion E S C.primary) : portion E S (D.pull T) = T := by
  apply le_antisymm
  · rintro _ ⟨_,hv,rfl⟩
    exact hv.2
  intro f hf
  obtain ⟨v,hv,he⟩ := h hf
  exact ⟨v,⟨hv,show restrict E S v ∈ T by rw [he]; exact hf⟩,he⟩

theorem back (hv : V ≤ C.primary) : D.pull (portion E S V) = V := by
  refine le_antisymm ?_ (fun v hm ↦ ⟨hv hm,⟨v,hm,rfl⟩⟩)
  intro v hm
  obtain ⟨w,hw,he⟩ := hm.2
  exact D.injective (hv hw) hm.1 he ▸ hw

theorem nonzero (hv : V ≤ C.primary) : portion E S V ≠ ⊥ ↔ V ≠ ⊥ := by
  have he : portion E S ⊥ = ⊥ := Submodule.map_bot _
  constructor
  · exact fun h e ↦ h (by rw [e,he])
  intro h e
  exact h (le_bot_iff.mp (D.recover hv bot_le (by rw [e,he])))

theorem finite (hv : V ≤ C.primary) :
    FiniteDimensional ℂ (portion E S V) ↔ FiniteDimensional ℂ V := by
  let f := (restrict E S).domRestrict V
  have hi : Function.Injective f := fun v w h ↦ Subtype.ext (D.injective (hv v.prop) (hv w.prop) h)
  have he : LinearMap.range f = portion E S V := LinearMap.range_domRestrict _ _
  rw [← he]
  let e := LinearEquiv.ofInjective f hi
  exact ⟨fun _ ↦ e.symm.finiteDimensional,fun _ ↦ e.finiteDimensional⟩

end Domain

end BMSZ.Theory.SiegelProper
