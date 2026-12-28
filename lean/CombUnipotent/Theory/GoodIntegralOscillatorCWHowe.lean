import CombUnipotent.Theory.GoodIntegralOscillatorCWSub

/-! # Finite-rank compact convolution on the full family from Howe admissibility -/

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

/-- Finiteness of each irreducible compact multiplicity in the trivial
full lift on an actual normalized diagram with this target. -/
def LiftMultiplicity (R : ClassicalGroup) : Prop :=
  ∀ {A U S : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n),
    d.Phases → IrreducibleMultiplicity R.native.K.subtype (residual d.ambient)

theorem ModuleOf.rank (h : ModuleOf R π) (hm : LiftMultiplicity R) : Rank R π := by
  induction h with
  | lift d p =>
    exact InductionStep.admissible (complete d.ambient) (inverse_compact d.ambient) (hm d p)
  | scalar b n c => exact scalar_rank b (.scalar b n c)
  | twist χ _ ih => exact ih.twist χ
  | @indexed I _ E _ _ _ _ t a ih =>
    exact admissible_sum (π := fun i ↦ ⇑(t i)) (fun i ↦ (a i).inverse) ih
  | pair a b ih jh => exact ih.pair a b jh
  | sub a _ hc hs ih => exact ih.sub a _ hc hs

theorem FullAt.range (h : FullAt R) (hm : LiftMultiplicity R)
    (hx : ModuleOf R π) (hy : ModuleOf R σ) : ClosedImages π σ :=
  h.images hx hy (hy.rank hm)

theorem FullAt.closed (h : FullAt R) (hm : LiftMultiplicity R) : ClosedAt R := by
  intro E F _ _ _ _ _ _ _ _ t u hx hy
  exact h.range hm hx hy

theorem Fullness.closed (h : Fullness) (hm : ∀ R, LiftMultiplicity R) : ClosedRange := by
  intro R
  exact FullAt.closed h (hm R)

end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
