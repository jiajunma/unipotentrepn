import CombUnipotent.Theory.SiegelPowersMoves
import CombUnipotent.Theory.SiegelPowersExcluded

/-! # Exclusion of the forbidden determinant characters in the given oscillator -/

noncomputable section

namespace BMSZ.Theory.SiegelPowers
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open SiegelCircle

variable {S A U R : ClassicalGroup} {l m n : ℕ}

theorem excluded (d : ClassicalGroup.Diagram S A U R l m n) (η : R.native.K → ℂ)
    (h : Excluded d η) (y : Model n)
    (hv : ∀ a : R.native.K, (Symplectic.target d.ambient).act a.val y = η a • y) :
    y = 0 := by
  obtain ⟨b,k,hr,hs,hk,hw⟩ := h
  apply vanish d.D₀.basis
  intro w hm
  obtain ⟨u,v,H⟩ := moves d.D₀.howe hr hm b hs
  refine ⟨u,v,k,hk,fun z hz ↦ ?_⟩
  obtain ⟨g,hg,hf,ha⟩ := H z hz
  obtain ⟨a,rfl⟩ := R.onto g
  let c : R.native.K := ⟨a,hg⟩
  let T := d.ambient.atPoint (a,1)
  refine ⟨T,η c,hv c,?_,?_⟩
  · have he := hw c
    rw [show angle b (SiegelRankOne.det R c) = z from hf] at he
    exact (Fock.vacuum_line d.D₀ (h := a) (g := 1) hg (Kernel.compact _).one_mem).1.trans
      (congrArg (· • Vacuum.vector n) he)
  intro x
  have hi := d.D₀.implements (a,1)
  simp only [map_one] at hi
  have he := Moment.Fock.Schrodinger.covariance d.D₀.basis
    (pair d.D₀.howe (R.native.defining.data.rep a) 1) T hi w
  rw [ha,map_add,map_smul] at he
  exact LinearMap.congr_fun he x

/-- Exclusion for all upper and lower oscillator diagrams on the given covers. -/
theorem exclusion : Exclusion := fun d η ↦ excluded d η

end BMSZ.Theory.SiegelPowers
