import CombUnipotent.Analysis.PositiveForm
import CombUnipotent.Analysis.NativeRallisJetNorm

/-! # Seminorms defined by nonnegative Hermitian forms -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open _root_.BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {E : Type} [AddCommGroup E] [Module ℂ E]

def HasForm (p : Seminorm ℂ E) : Prop :=
  ∃ J : Form E, ∀ x, J x x = ↑((p x)^2)

def gauge {J : Form E} (h : ∀ x, Nonnegative (J x x)) : Seminorm ℂ E :=
  let : PreInnerProductSpace.Core ℂ E := preInner h
  let : SeminormedAddCommGroup E := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  let : NormedSpace ℂ E := InnerProductSpace.Core.toNormedSpace
  normSeminorm ℂ E

theorem gauge_value {J : Form E} (h : ∀ x, Nonnegative (J x x)) (x : E) :
    gauge h x = Real.sqrt (J x x).re := rfl

theorem gauge_square {J : Form E} (h : ∀ x, Nonnegative (J x x)) (x : E) :
    J x x = ↑((gauge h x)^2) := by
  rw [gauge_value,Real.sq_sqrt (h x).1]
  exact Complex.ext rfl (h x).2

theorem HasForm.bounded {p : Seminorm ℂ E} {J : Form E}
    (h : ∀ x, J x x = ↑((p x)^2)) (x y : E) : ‖J x y‖ ≤ p x * p y := by
  have hn (z : E) : Nonnegative (J z z) := by
    rw [h]
    exact ⟨sq_nonneg _,rfl⟩
  have hb := InnerProductSpace.Core.norm_inner_le_norm (𝕜 := ℂ) (c := preInner hn) x y
  change ‖J x y‖ ≤ Real.sqrt (J x x).re * Real.sqrt (J y y).re at hb
  simpa only [h, Complex.ofReal_re, Real.sqrt_sq (apply_nonneg p _)] using hb

def pull {F : Type} [AddCommGroup F] [Module ℂ F] (J : Form F) (T : E →ₗ[ℂ] F) : Form E :=
  (J.comp T).compl₂ T

theorem pull_apply {F : Type} [AddCommGroup F] [Module ℂ F] (J : Form F)
    (T : E →ₗ[ℂ] F) (x y : E) : pull J T x y = J (T x) (T y) := rfl

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
