import CombUnipotent.Theory.SiegelCasimirRows

/-! # Projecting smooth functions with a quadratic character -/

noncomputable section

namespace BMSZ.Theory.SiegelComponent
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {K : Type} [Group K] [TopologicalSpace K] {χ : K →* ℂ}

/-- The scalar equal to one on the identity component and zero
on the other component in the two-component compact picture. -/
def mask (χ : K →* ℂ) (k : K) : ℂ := (1 + χ k) / 2

theorem constant (h : ∀ k, χ k ^ 2 = 1) {p : ℝ → K} (hp : Direction p) (k : K) (t : ℝ) :
    mask χ (k * p t) = mask χ k := by
  have he : χ (p t) = 1 := by
    rw [← add_halves t,hp.add,map_mul,← sq,h]
  rw [mask,mask,map_mul,he,mul_one]

theorem smooth (h : ∀ k, χ k ^ 2 = 1) (hc : Continuous χ) (f : K → ℂ) (n : ℕ)
    (hf : Extension.order {d | Direction d} f n) :
    Extension.order {d | Direction d} (fun k ↦ mask χ k * f k) n := by
  induction n generalizing f with
  | zero => exact ((continuous_const.add hc).div_const _).mul hf
  | succ n ih =>
    refine ⟨((continuous_const.add hc).div_const _).mul hf.1,?_⟩
    intro p hp
    obtain ⟨g,hg,he⟩ := hf.2 p hp
    refine ⟨_,ih g hg,fun k ↦ ?_⟩
    simp only [constant h hp]
    exact (he k).const_mul _

end BMSZ.Theory.SiegelComponent
