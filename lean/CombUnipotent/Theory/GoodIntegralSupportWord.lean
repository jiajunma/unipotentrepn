import CombUnipotent.Theory.GoodIntegralSupportRegular

/-! # Local matrix coordinates for words with continuous parameters -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology Metric BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Schwartz

variable {X P G V A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace P] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : G →* A} {u : V → G} {w a : X → P → G}

def MatrixParameter (B : G →* A) (w : X → P → G) : Prop :=
  ∀ p : P, ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D)
    (z : P → D) (F : X × D → G), ContinuousAt z p ∧ Continuous F ∧
      ContDiff ℝ ∞ (B ∘ F) ∧ ∀ᶠ q in 𝓝 p, ∀ x, w x q = F (x,z q)

omit [CompleteSpace A] in
theorem MatrixParameter.mul (hw : MatrixParameter B w) (ha : MatrixParameter B a) :
    MatrixParameter B (fun x p ↦ w x p * a x p) := by
  intro p
  obtain ⟨D,_,_,z,F,hz,hF,hb,he⟩ := hw p
  obtain ⟨E,_,_,t,T,ht,hT,hc,hs⟩ := ha p
  let i (y : X × D × E) := (y.1,y.2.1)
  let j (y : X × D × E) := (y.1,y.2.2)
  have hi : ContDiff ℝ ∞ i := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hj : ContDiff ℝ ∞ j := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  refine ⟨D × E,inferInstance,inferInstance,fun q ↦ (z q,t q),fun y ↦ F (i y) * T (j y),
    hz.prodMk ht,(hF.comp hi.continuous).mul (hT.comp hj.continuous),?_,?_⟩
  · simp only [Function.comp_def,map_mul]
    exact (hb.comp hi).mul (hc.comp hj)
  · filter_upwards [he,hs] with q hq hq'
    exact fun x ↦ congrArg₂ (· * ·) (hq x) (hq' x)

variable (hu : Extension.Product {d | Direction d} u)
  (c : Extension.MatrixFrame B u) (hc : Continuous B)

include hu c hc in
theorem matrix_parameter (hw : Word w) : MatrixParameter B w := by
  induction hw with
  | compact a ha =>
    obtain ⟨v,_,hv,he⟩ := c.retract hc hu.continuous hu.zero (word_regular hc hu)
    intro p
    let t (q : P) := (a p)⁻¹ * a q
    have ht : Tendsto t (𝓝 p) (𝓝 1) :=
      (continuous_const.mul ha).tendsto' _ _ (inv_mul_cancel _)
    have hB := (hc.tendsto' _ _ (map_one B)).comp ht
    refine ⟨V,inferInstance,inferInstance,v ∘ B ∘ t,fun y ↦ a p * u y.2,?_,
      continuous_const.mul (hu.continuous.comp continuous_snd),?_,?_⟩
    · rw [ContinuousAt,Function.comp_apply,Function.comp_apply,
        show t p = 1 from inv_mul_cancel _,map_one]
      exact hv.continuousAt.tendsto.comp hB
    · simp only [Function.comp_def,map_mul]
      exact contDiff_const.mul ((word_regular hc hu).comp contDiff_snd)
    · filter_upwards [ht.eventually he] with q hq
      intro x
      rw [Function.comp_apply,Function.comp_apply,hq]
      exact (mul_inv_cancel_left _ _).symm
  | line d hd l =>
    intro p
    refine ⟨ℝ,inferInstance,inferInstance,fun _ ↦ 0,fun y ↦ d (l y.1),continuousAt_const,
      hd.cont.comp (l.continuous.comp continuous_fst),?_,Eventually.of_forall fun _ _ ↦ rfl⟩
    exact (line_regular hc hd).comp (l.contDiff.comp contDiff_fst)
  | mul _ _ i j => exact i.mul j

include hu c hc in
theorem parameter {f : G → ℂ} (hf : ∀ y, ContDiff ℝ ∞ (fun x ↦ f (y * u x)))
    (hw : Word w) : Parameter (fun x p ↦ f (w x p)) := by
  obtain ⟨v,_,hv,he⟩ := c.retract hc hu.continuous hu.zero (word_regular hc hu)
  intro p
  obtain ⟨D,_,_,z,F,hz,hF,hb,hs⟩ := matrix_parameter hu c hc hw p
  refine ⟨D,inferInstance,inferInstance,z,f ∘ F,hz,
    Extension.ordinary_in_matrix hv he hf hF hb,?_⟩
  filter_upwards [hs] with q hq
  exact fun x ↦ congrArg f (hq x)

end Directional.Schwartz

end BMSZ.Theory.GoodIntegral
