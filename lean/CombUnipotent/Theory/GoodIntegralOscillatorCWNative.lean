import CombUnipotent.Theory.GoodIntegralOscillatorCWDerivative

/-! # Differentials in the native matrix coordinates for every registered module -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms

namespace CW

variable {R : ClassicalGroup} {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {π : R.G →* (X →L[ℂ] X)} {σ : R.G →* (Y →L[ℂ] Y)}

open Moment

variable {V J : Type} [AddCommGroup V] [Module ℂ V]
  {P : Moment.Paths V R.G J} (hp : ∀ i, Direction (P.line i))

include hp in
theorem ModuleOf.differential (h : ModuleOf R π) : Nonempty (Differential P π) := by
  induction h with
  | lift d => exact lift_diff hp d
  | scalar b n c =>
    rcases c with rfl|rfl
    · exact section_diff hp b n.continuous
    exact section_diff hp b (n.continuous.comp continuous_inv)
  | twist χ _ ih => exact twist_diff hp χ (Classical.choice ih)
  | @indexed I _ E _ _ _ _ t _ ih =>
    exact ⟨Differential.product (t := fun i ↦ ⇑(t i)) (fun i ↦ Classical.choice (ih i))⟩
  | pair _ _ ih jh => exact pair_diff (Classical.choice ih) (Classical.choice jh)
  | sub a _ hc hs ih =>
    have := a.frechet.poly
    exact ⟨(Classical.choice ih).subspace hc hs⟩

theorem ModuleOf.native (h : ModuleOf R π) (d : R.CoverData) :
    Nonempty (Differential (R.native.paths d.finite) π) := by
  refine h.differential fun i ↦ ?_
  have a := (R.native.axes d.finite).axis i
  exact ⟨a.cont,a.zero,a.add⟩

/-- A generated module over a group lacking any finite-cover data
can only be a product over an empty family, or a zero subspace thereof. -/
theorem ModuleOf.trivial (h : ModuleOf R π) (hn : ¬ Nonempty R.CoverData) :
    Subsingleton X := by
  induction h with
  | lift d p => exact (hn ⟨p.large⟩).elim
  | @scalar _ _ _ _ _ F k => exact (hn ⟨(F.phase k).large⟩).elim
  | twist _ _ ih => exact ih
  | indexed _ ih => exact ⟨fun x y ↦ funext fun i ↦ (ih i).elim _ _⟩
  | pair _ _ ih jh => infer_instance
  | sub _ _ _ _ ih => infer_instance

end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
