import CombUnipotent.Theory.SiegelCasimirComponents

/-! # Multiplicity one on one component controls the full compact picture -/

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

namespace Components
variable (D : Components L χ) {a c : ℂ}

theorem change (hu : U ≤ D.primary) (hn : U ≠ ⊥) (hv : V.map (D.join a c) ≠ ⊥) :
    U.map (D.join a c) ≠ ⊥ := by
  intro he
  obtain ⟨v,hm,hv'⟩ := U.ne_bot_iff.mp hn
  have hz : D.join a c v = 0 := by
    have hs : D.join a c v ∈ U.map (D.join a c) := ⟨v,hm,rfl⟩
    rwa [he,Submodule.mem_bot] at hs
  have h₁ := congrArg D.proj hz
  simp only [D.value,map_add,map_smul,D.full v (hu hm),D.apart v (hu hm),
    map_zero,smul_zero,add_zero] at h₁
  have ha : a = 0 := (smul_eq_zero.mp h₁).resolve_right hv'
  apply hv
  suffices he' : D.join a c = 0 by rw [he',Submodule.map_zero]
  rcases D.inverse with hs|hs
  · rw [join,ha,hs,zero_smul,smul_zero,zero_add]
  rw [D.value,h₁,zero_add] at hz
  have hc : c = 0 := (smul_eq_zero.mp hz).resolve_right fun hs' ↦
    hv' ((hs v).symm.trans (by rw [hs',map_zero]))
  rw [join,ha,hc,zero_smul,zero_smul,zero_add]


end Components

end BMSZ.Theory.SiegelCasimir
