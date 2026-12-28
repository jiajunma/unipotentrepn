import CombUnipotent.Theory.SiegelCasimirCompact

/-! # Two compact components and the relative sign of a copy -/

noncomputable section

namespace BMSZ.Theory.SiegelCasimir
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelBarrier SiegelSteps
variable {n : ℕ} {b : Bool} {x y : Fin n → ℕ} {i : Fin n}

variable {R : ClassicalGroup} {L : Sections R} {χ : R.native.K →* ℂ}
  {V W U : Submodule ℂ L.X} {f g : Module.End ℂ L.X}

/-- Restriction to the first component followed by extension by zero,
and translation interchanging the components. For a connected compact
picture take the identity projection and zero translation. -/
structure Components (L : Sections R) (χ : R.native.K →* ℂ) where
  proj : Module.End ℂ L.X
  swap : Module.End ℂ L.X
  left : Equivariant L χ proj
  right : Equivariant L χ swap
  disjoint : ∀ v, proj (swap (proj v)) = 0
  resolve : ∀ v, proj v + swap (proj (swap v)) = v
  inverse : swap = 0 ∨ ∀ v, swap (swap v) = v

namespace Components
variable (D : Components L χ) {a c : ℂ}

def primary : Submodule ℂ L.X := LinearMap.range D.proj

theorem full (v : L.X) (hv : v ∈ D.primary) : D.proj v = v := by
  obtain ⟨u,rfl⟩ := hv
  simpa only [D.disjoint,map_zero,add_zero] using D.resolve (D.proj u)

theorem apart (v : L.X) (hv : v ∈ D.primary) : D.proj (D.swap v) = 0 := by
  obtain ⟨u,rfl⟩ := hv
  exact D.disjoint u

def join (a c : ℂ) : Module.End ℂ L.X := a • (1 : Module.End ℂ L.X) + c • D.swap

theorem value (a c : ℂ) (v) : D.join a c v = a • v + c • D.swap v := rfl

theorem equivariant (a c : ℂ) : Equivariant L χ (D.join a c) := by
  intro k hk v
  rw [D.value,D.value,D.right k hk,map_add,map_smul,map_smul]

/-- The coefficient on the second copy can be negated without
changing whether the resulting copy is nonzero. -/
theorem flip (hu : U ≤ D.primary) (hne : U.map (D.join a c) ≠ ⊥) :
    U.map (D.join a (-c)) ≠ ⊥ := by
  intro he
  apply hne
  apply le_bot_iff.mp
  rintro _ ⟨v,hv,rfl⟩
  have hz : D.join a (-c) v = 0 := by
    have hm : D.join a (-c) v ∈ U.map (D.join a (-c)) := ⟨v,hv,rfl⟩
    rwa [he,Submodule.mem_bot] at hm
  have h₁ := congrArg D.proj hz
  simp only [D.value,map_add,map_smul,D.full v (hu hv),D.apart v (hu hv),
    map_zero,smul_zero,add_zero] at h₁
  rw [D.value,h₁,zero_add,neg_smul,neg_eq_zero] at hz
  rw [D.value,h₁,hz,zero_add]
  exact Submodule.zero_mem _

end Components

end BMSZ.Theory.SiegelCasimir
