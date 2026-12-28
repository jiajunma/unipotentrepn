import CombUnipotent.Theory.GoodDoubleMomentRadius

/-! # The weighted product integral in the actual doubled comparison -/

noncomputable section

namespace BMSZ.Theory.GoodDoubleMoment
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

open Symplectic.Two

variable {S A U : ClassicalGroup} {l m : ℕ} {B : Oscillator (S.G × A.G) l}
    {C : Oscillator (U.G × S.G) m} {μ θ φ : ℝ}
    {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
    (Z : Two.Averages S.dg A.dg π J B C S.sig A.sig U.sig S.native.coord
      A.native.coord μ A.native.profile)
    (h : Two.Margins S.sig A.sig U.sig μ)

/-- Strict residual margins after spending θ on the original source
and φ on the intermediate group. -/
structure Window (s a u : Signature) (μ θ φ : ℝ) : Prop where
  left : θ < first s a μ
  right : φ < second s a u
  joint : s.kind.delta + θ + φ < first s a μ + second s a u

include h in
theorem native (w : Window S.sig A.sig U.sig μ θ φ) :
    All S.dg A.dg (exponent S A θ φ) Z.Ω.integrand := by
  have := S.σfinite
  have := A.σfinite
  obtain ⟨X⟩ := Z.input (A.native.haar A.dg) h A.native.hc
  let L := S.native.haar S.dg
  let N := A.native.haar A.dg
  obtain ⟨hw,hv,hj⟩ := w
  unfold first second at *
  have bounds := double_bounds (N := S.sig.dim - θ) (N' := A.sig.dim - φ)
    (N'' := U.sig.dim) X (S.sig.restrictedDensity L.subset L.pos) S.native.hc
    L.cartan N.cartan S.continuous.measurable A.continuous.measurable Z.cont.measurable
    (sq_nonneg _) S.sig.kind.beta_eq rfl (by linarith) (by linarith) (by linarith)
  exact all Z.source Z.first Z.last Z.Ω (continuous_exponent S A θ φ).measurable
    (adjust θ φ) bounds

end BMSZ.Theory.GoodDoubleMoment
