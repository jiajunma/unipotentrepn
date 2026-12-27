import CombUnipotent.Theory.GoodAbsoluteNative

/-! # Strict convergence at every admissible radial exponent -/

noncomputable section

namespace BMSZ.Theory.GoodAbsolute
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

variable {S A : ClassicalGroup} {l : ℕ} {Ω : Oscillator (S.G × A.G) l}
    {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] {μ θ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
    (D : DualPair S.native.defining A.native.defining Ω)
    (hd : A.sig.kind = S.sig.kind.dual) (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)

include D hd hπ hb in
theorem weighted (hθ : θ < first S.sig A.sig μ) :
    ∃ p q c, 0 < c ∧ Nonempty (MatrixIntegral A.dg (coefficients π J)
      (weight (radius A) (A.sig.kind.alpha * θ) (fun g ↦ Ω.coeff (1,g))) p q c) := by
  obtain ⟨W,p,r,hW,⟨Y⟩,hp,hr,ha⟩ := control hb
  let X := Symplectic.lastChart hd (D.frames hd) S.native.defining.data.identity
  obtain ⟨q,w,hq,hw,hh⟩ := oscillator_coeffBound X.op X.cont X.u X.v
  have hΩ := hh (fun g ↦ Ω.coeff (1,g)) A.native.coord (fun _ ↦ (0 : Coord 0)) X.model
  simp only [joint_right_zero] at hΩ
  refine ⟨_,_,weighted_matrix Y (A.native.haar A.dg).cartan hW.measurable
    (radius_continuous A).measurable (N := S.sig.dim) hθ hp hq hr hw ha hΩ ?_⟩
  intro x y u v
  exact (((ClassicalGroup.pairing hb).comp ((hπ x).prodMk (continuous_const (y := u)))).mul
    ((Ω.coeff_continuous y v).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable

end BMSZ.Theory.GoodAbsolute
