import CombUnipotent.Analysis.WeakSmoothGeometric

/-! # Measurability of the full product from the smooth oscillator split -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

variable {G : Type*} [MeasurableSpace G] {dg : Measure G}
  {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
  [IsTopologicalAddGroup U] [IsTopologicalAddGroup V]
  {A : G → Pairing E U} {B : G → Pairing F V}
  {p : Seminorm ℂ E} {q : Seminorm ℂ F} {r : Seminorm ℂ U} {w : Seminorm ℂ V}
  {a b : G → ℝ}

/-- No measurability of the multiplier or the majorant is required. -/
theorem measurable_times {X Y : Type*} {i : X → E} {j : Y → U}
    (hi : DenseRange i) (hj : DenseRange j) (hp : Continuous p) (hr : Continuous r)
    (hA : CoeffBound A p r a) (m : G → ℂ)
    (hm : ∀ x y, AEStronglyMeasurable (fun g ↦ m g * A g (i x) (j y)) dg) (x u) :
    AEStronglyMeasurable (fun g ↦ m g * A g x u) dg := by
  refine pairing_measurable hi hj hp hr (fun g ↦ m g • A g)
    (M := fun g ↦ ‖m g‖ * |a g|) (fun _ ↦ by positivity) ?_ hm x u
  intro g y v
  change ‖m g * A g y v‖ ≤ _
  rw [norm_mul]
  have h := (hA g y v).trans (mul_le_mul_of_nonneg_left (le_abs_self _)
    (mul_nonneg (apply_nonneg p y) (apply_nonneg r v)))
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg (m g))).trans_eq (by ring)

variable [Group G] {s : Kind} {n d N : ℕ} {μ : ℝ}
  {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {π : Action G P} {τ : Action G Q}
  {D : Data dg s n d N μ} {X Z : Type*}
  {J : E →L⋆[ℂ] U} {L : F →L⋆[ℂ] V}
  (R : SmoothFamily D π τ X Z A B J L)

include R in
theorem SmoothFamily.measurable_product (hJ : DenseRange J) (hL : DenseRange L)
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) (hw : Continuous w)
    (hA : CoeffBound A p r a) (hB : CoeffBound B q w b) (x y u v) :
    AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg := by
  have hs : DenseRange (fun z : finiteSums R.osc ↦ (z : F)) := by
    exact R.denseOsc.mono fun x hx ↦ ⟨⟨x,hx⟩,rfl⟩
  refine measurable_times hs (hL.comp hs L.continuous) hq hw hB (fun g ↦ A g x u) ?_ y v
  intro f v'
  simp only [Function.comp_apply,mul_comm (A _ _ _)]
  refine measurable_times R.denseInput (hJ.comp R.denseInput J.continuous)
    hp hr hA (fun g ↦ B g f (L v')) ?_ x u
  intro i j
  obtain ⟨d,z,k,hz⟩ := f.prop
  obtain ⟨e,t,l,ht⟩ := v'.prop
  simp only [Function.comp_apply,hz,ht,map_sum,LinearMap.sum_apply,Finset.sum_mul]
  refine Finset.aestronglyMeasurable_fun_sum _ fun a' _ ↦ ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun b' _ ↦ ?_
  have h := ((R.first j i (t a') (z b')).1.mul (R.last (l a') (k b')).1).aestronglyMeasurable
    (μ := dg)
  convert h using 1
  ext1 g
  rw [Pi.mul_apply,R.inputProduct,R.oscProduct,mul_comm (_ * _),mul_assoc]

variable [Module ℝ F] [IsScalarTower ℝ ℂ F] [ContinuousSMul ℂ F]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] [ContinuousSMul ℂ V]
  {M : Type*} [TopologicalSpace M] [CompactSpace M] {l : ℕ}

include R in
theorem SmoothFamily.measurable_of_model (hJ : DenseRange J) (hL : DenseRange L)
    (hp : Continuous p) (hr : Continuous r) (hA : CoeffBound A p r a)
    (m : M → Model l →ₗ[ℝ] Model l) (hm : Continuous fun z : Model l × M ↦ m z.2 z.1)
    (i : F →L[ℝ] Model l) (j : V →L[ℝ] Model l)
    (hB : ∀ g y v, InModel m (i y) (j v) s.mult d N (D.T.coord g) (0 : Coord 0) (B g y v))
    (x y u v) : AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg := by
  obtain ⟨q,w,hq,hw,hh⟩ := oscillator_coeffBound m hm i j
  exact R.measurable_product hJ hL hp hq hr hw hA (hh B D.T.coord _ hB) x y u v

end BMSZ.Analysis.Positive
