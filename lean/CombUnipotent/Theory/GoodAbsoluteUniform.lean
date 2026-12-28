import CombUnipotent.Theory.GoodAbsoluteExhaust
import CombUnipotent.Analysis.IntegralTenIntegrate

/-! # Exhaustion of a single lift on the two completed tensor spaces -/

noncomputable section

namespace BMSZ.Theory.GoodAbsolute
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

variable {S A : Stage} {x : ℕ} {X : Smooth A} (T : Theta S X x)
    (b : Witness X) (M : T.Integral b)


open Filter Bornology

attribute [local instance] CompletedTensor.polynormable Symplectic.Two.model_poly

def UniformLimit : Prop :=
  ∀ {ι : Type} {f : Filter ι} {r : ι → ℝ} {C : ι → Set A.G}, Tendsto r f atTop →
    (∀ᶠ i in f, MeasurableSet (C i) ∧ {g | radius A.toClassicalGroup g < r i} ⊆ C i) →
    ∀ {U : Set (CompletedTensor X.E (Model T.l))}
      {V : Set (CompletedTensor b.U (Model T.l))}, IsVonNBounded ℂ U → IsVonNBounded ℂ V →
    TendstoUniformlyOn (fun i z ↦ ∫ g in C i, M.matrix.integrand g z.1 z.2 ∂A.dg)
      (fun z ↦ M.matrix.form z.1 z.2) f (U ×ˢ V)

theorem uniform_limit : UniformLimit T b M := by
  intro ι f r C hr hc U V hu hv
  have hd := Kind.delta_pos S.sig.kind
  obtain ⟨W⟩ := selected T b M (S.sig.kind.delta / 2)
    (below T.descent (by rw [add_zero]; exact half_lt_self hd))
  refine W.exhaust (radius_continuous _).measurable
    (mul_pos A.sig.kind.alpha_pos (half_pos hd)) ?_ hr M.matrix.absolute hu hv
  exact hc.mono fun i h ↦ ⟨h.1,fun g hg ↦ le_of_not_gt fun a ↦ hg (h.2 a)⟩

end BMSZ.Theory.GoodAbsolute
