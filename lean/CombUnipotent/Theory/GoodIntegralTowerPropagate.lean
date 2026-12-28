import CombUnipotent.Theory.GoodIntegralTowerRadial

/-! # Haar integration of a common radial envelope through a lift -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.TowerBounds
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

open Analysis.ActualMargins

variable {A S : Stage} {e : ℝ} {x : ℕ}

def kernel (S A : Stage) (h : S.G) (g : A.G) : ℝ :=
  Real.exp (Analysis.joint A.sig.kind.alpha A.sig.kind.beta S.sig.dim A.sig.dim
    (S.native.coord h) (A.native.coord g))

theorem dual_mult (d : Successor S A x) :
    A.sig.kind.mult = S.sig.kind.mult := by rw [d.dual,Kind.dual_mult]

theorem dual_delta (d : Successor S A x) :
    A.sig.kind.delta = S.sig.kind.delta := by rw [Kind.delta,Kind.delta,dual_mult d]

/-- The deficit of the output is bounded by the deficit of the input.
The scalar bound is valid for every function dominated by this kernel. -/
theorem propagate (d : Successor S A x) (he : 0 ≤ e) (hd : e < S.sig.kind.delta)
    (U : Radial A (A.order - e)) :
    ∃ V : Radial S (S.order - e), ∀ c : ℝ, 0 ≤ c → ∀ h : S.G, ∀ f : A.G → ℂ,
      AEStronglyMeasurable f A.dg →
      (∀ g, ‖f g‖ ≤ c * kernel S A h g * U.onGroup g) →
      Integrable f A.dg ∧ (∫ g, ‖f g‖ ∂A.dg) ≤ c * V.onGroup h := by
  obtain ⟨μ,hu,hm⟩ := step_order d U
  let a := A.native.haar A.dg
  let X : Input A.sig.kind.mult (A.sig.kind.mult ^ 2) (A.sig.kind.nu A.sig.dim) μ
      A.native.profile (A.sig.restricted a.region a.b) U.val :=
    ⟨Data.mult_pos _,A.native.hc,A.sig.restrictedDensity a.subset a.pos,
      fun t ↦ (U.pos t).le,hu⟩
  have H : HC (A.sig.kind.mult / 2) (A.sig.kind.mult ^ 2)
      (S.sig.kind.nu S.sig.dim) S.native.profile := by
    rw [dual_mult d]
    exact S.native.hc
  have hδ : A.sig.kind.mult ^ 2 = A.sig.kind.mult / 2 * S.sig.kind.delta := by
    rw [← dual_delta d]
    exact A.sig.kind.beta_eq
  obtain ⟨L,_,hL,z⟩ := haar_lift X H a.cartan U.cont.measurable (sq_nonneg _) hδ
    (N := S.sig.dim) (D := ActualMargins.first S.sig A.sig μ)
    rfl ((sub_pos.mpr hd).trans_le hm) A.sig.dim
  rw [dual_mult d] at hL
  obtain ⟨W,hW,hp,hLW,ow⟩ :=
    ActualExtension.regularize (Data.mult_pos S.sig.kind).le S.native.hc hL
  let v : Radial S _ := ⟨W,hW,hp,ow⟩
  have hl : loss S.sig.kind.delta (ActualMargins.first S.sig A.sig μ) ≤ e :=
    max_le (by linarith) he
  have horder := v.decrease (ν := S.order - e) (.inl (by rw [d.order]; linarith))
  refine ⟨⟨W,hW,hp,horder⟩,fun c hc h f hf hfg ↦ ?_⟩
  have q := z c hc (S.native.coord h) f hf hfg
  exact ⟨q.1,q.2.1.trans (mul_le_mul_of_nonneg_left (hLW _) hc)⟩

end BMSZ.Theory.GoodIntegral.TowerBounds
