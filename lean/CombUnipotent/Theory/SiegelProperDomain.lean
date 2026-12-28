import CombUnipotent.Theory.SiegelProperFactors
import CombUnipotent.Theory.SiegelProperQuotient

/-! # Actual sections as continuous functions on the defining group -/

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

def restrict : L.X →ₗ[ℂ] (H Q → ℂ) where
  toFun v Y := S.compact v (lift E Y)
  map_add' := fun v w ↦ by ext Y; rw [map_add,add_apply]; rfl
  map_smul' := fun c v ↦ by ext Y; rw [map_smul,smul_apply]; rfl

def portion (V : Submodule ℂ L.X) := V.map (restrict E S)

structure Domain (_E : SiegelWitt.Basis u Q) (S : ScalarSection u ψ L)
    (C : Components L χ) (n : ℕ) : Prop where
  sheet : Sheet m b χ
  normalized : SiegelGraph.Model.Normalized S n
  support : ∀ v, v ∈ C.primary ↔ ∀ a, χ a ≠ 1 → S.compact v a = 0

namespace Domain
variable {E S} (D : Domain E S C n)
include D

theorem values (v : L.X) (a : First χ) :
    restrict E S v (D.sheet.graph E a) = S.compact v a.val :=
  SiegelRotation.constant E D.normalized _ _ (image E (D.sheet.graph E a)) v

theorem continuous (v : L.X) : Continuous (restrict E S v) := by
  apply (D.sheet.quotient E).continuous_iff.mpr
  have he : restrict E S v ∘ D.sheet.graph E = (S.compact v) ∘ Subtype.val := funext (D.values v)
  rw [he]
  exact (S.compact v).continuous.comp continuous_subtypeVal

theorem injective {v w : L.X} (hv : v ∈ C.primary) (hw : w ∈ C.primary)
    (he : restrict E S v = restrict E S w) : v = w := by
  apply S.inj
  ext1 a
  by_cases ha : χ a = 1
  · exact (D.values v ⟨a,ha⟩).symm.trans ((congrFun he _).trans (D.values w ⟨a,ha⟩))
  rw [(D.support _).mp hv a ha,(D.support _).mp hw a ha]

theorem recover (hv : V ≤ C.primary) (hw : W ≤ C.primary)
    (h : portion E S V ≤ portion E S W) : V ≤ W := by
  intro v h'
  obtain ⟨w,hw',he⟩ := h (show restrict E S v ∈ portion E S V from ⟨v,h',rfl⟩)
  exact D.injective (hw hw') (hv h') he ▸ hw'

end Domain

end BMSZ.Theory.SiegelProper
