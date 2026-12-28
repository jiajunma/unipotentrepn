import CombUnipotent.Theory.GoodIntegralOscillatorCWLifting

/-! # A single full-faithfulness theorem on compact-finite modules -/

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

attribute [local instance] dk_inv
variable (hx : ModuleOf R π) (hy : ModuleOf R σ)

/-- Continuous extension of every compact and infinitesimal intertwiner
from the compact-finite vectors of a closed submodule to those of a
Hausdorff quotient. The paths are fixed by the native matrix group. -/
def FullAt (R : ClassicalGroup) : Prop :=
  ∀ (d : R.CoverData) {E F : Type}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {t : R.G →* (E →L[ℂ] E)} {u : R.G →* (F →L[ℂ] F)},
      ModuleOf R t → ModuleOf R u →
      Globalization.OnLayers (R.native.paths d.finite) R.native.K.subtype t u

def Fullness : Prop := ∀ {R : ClassicalGroup}, FullAt R

include hx hy in
theorem FullAt.images (h : FullAt R) (ha : Admissible R.dk R.native.K.subtype σ) :
    ClosedImages π σ := by
  intro p he
  have := hx.frechet.poly
  have := hy.frechet.poly
  have := hy.frechet.t2
  by_cases hd : Nonempty R.CoverData
  · obtain ⟨d⟩ := hd
    exact Globalization.closed_of_finite (h d hx hy) (Classical.choice (hx.native d))
      (Classical.choice (hy.native d)) hy.admits p he (finite_lift hx hy ha p he)
  have := hx.trivial hd
  exact (Set.finite_range p).isClosed

end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
