import CombUnipotent.Analysis.OpenCellGeometryIntegral

/-! # Quotient integration and the geometric form of Lemma 7.6 -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Topology ContDiff

variable {G H X Y Y' E F W U V D : Type*} [Group G] [Group H]
  [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology G] [CompactSpace X]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [PolynormableSpace ℂ U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {σ : G → U →L[ℂ] U}
  {M : Model H Y F W χ ρ} {N : Model H Y' V D χ σ}
  {μ : Measure G} {ν : Measure X} {B : Pairing E U}
  {A : G → Pairing E U} {S : G → Pairing F V}
  {K : Picture M X} {L : Picture N X}


omit [OpensMeasurableSpace G] [SecondCountableTopology G]
  [OpensMeasurableSpace X] [CompactSpace X] in
theorem comparison_of_measure [IsFiniteMeasure ν] [SigmaFinite μ]
    {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {π : X × G → Ω} (hp : MeasurePreserving π (ν.prod μ) m)
    (density : F → V → Ω → ℂ)
    (hd : ∀ f v, AEStronglyMeasurable (density f v) m)
    (horb : ∀ f v, ∀ᵐ z ∂ν.prod μ,
      density f v (π z) = K.restrict f z.2 z.1 * L.restrict v z.2 z.1)
    (hint : ∀ f, Integrable (fun z : X × G ↦ K.restrict f z.2 z.1) (ν.prod μ))
    (hmeas : ∀ v, AEStronglyMeasurable (fun z : X × G ↦ L.restrict v z.2 z.1) (ν.prod μ))
    (hbd : ∀ v, ∃ C : ℝ, ∀ z : X × G, ‖L.restrict v z.2 z.1‖ ≤ C)
    (T : G → F → F) (hT : ∀ g f y, M.value (T g f) y = χ g * M.value f (M.a g y))
    (ha : ∀ h g y, M.a g (M.a h y) = M.a (h*g) y)
    (hS : ∀ g f v, S g f v = ∫ y, density (T g f) v y ∂m)
    (hχ : ∀ g, χ g * χ g = 1)
    (hc : Continuous fun z : E × U ↦ B z.1 z.2)
    (hl : ∀ w, Continuous fun g ↦ M.δ g w)
    (hr : ∀ w, Continuous fun g ↦ N.δ g w)
    (hρ : ∀ h g x, ρ (h*g) x = ρ h (ρ g x)) (hσ : ∀ y, σ 1 y = y)
    (hinv : ∀ g x y, B (ρ g x) (σ g y) = B x y)
    (hA : ∀ g x y, A g x y = B (ρ g x) y) :
    Comparison K L μ ν B A S := by
  refine ⟨hχ,hc,fun _ _ ↦ hl _,fun _ _ ↦ hr _,fun x y h g ↦ ?_,fun g x y ↦ ?_,fun f v ↦ ?_⟩
  · rw [hρ,hinv,hσ]
  · rw [hA,hσ]
  · filter_upwards with g
    rw [hS]
    exact (cell_formula χ hp density hd horb hint hmeas hbd T (fun g f h x ↦ by
      rw [Picture.restrict,hT,ha,Picture.restrict,mul_inv_rev,inv_inv]) f v g).2

variable [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
  [IsUniformAddGroup U] [CompleteSpace U] [T2Space U]
  [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  [PolynormableSpace ℂ D] [CompleteSpace D] [T2Space D]
  [IsFiniteMeasure ν] [SigmaFinite μ] [MeasurableMul₂ G] [MeasurableInv G]
  [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
  (c : Comparison K L μ ν B A S) (d : Extension μ M) (d' : Extension μ N)
  {r : Seminorm ℂ (CompletedTensor E F)} {s : Seminorm ℂ (CompletedTensor U V)}
  {C : ℝ} (I : MatrixIntegral μ A S r s C)




variable [ν.IsOpenPosMeasure] {Z : Type*} [NormedAddCommGroup Z]
  [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] {z : X → Z}

include c in
set_option maxHeartbeats 600000 in
/-- In the compact picture multiplication by smooth scalar flag tests
suffices. No smoothness of the paired coefficients is required. -/
theorem Comparison.quotient_of_flag
    (hl : IsOpenMap d.map ∧ Function.Surjective d.map) (hr : DenseRange d'.map)
    (y₀ : Y') (h₀ : DenseRange (fun w : fixed N.δ ↦ N.fib.ev y₀ w.val))
    (htrans : ∀ x, ∃ k, N.b k (L.base x) = y₀)
    (hz : Continuous z)
    (he : ∀ u v x y, z x = z y →
      B (K.ev x u) (L.ev x v) = B (K.ev y u) (L.ev y v))
    (hm : ∀ v, ∀ b : Z → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b →
      ∃ v', ∀ x, L.ev x v' = (b (z x) : ℂ) • L.ev x v)
    (sep : ∀ u, (∀ v, B u v = 0) → u = 0) :
    Realizes I.form d.map M.source M.target := by
  refine realizes_of_dense (c.completed d d' I) (c.compact.continuous_form ν)
    ?_ hr hl.1 hl.2 d.equivariant
  intro u hu
  apply K.detect
  intro x
  apply sep
  intro v
  refine (L.dense_of_one y₀ h₀ htrans x).induction_on v
    (isClosed_eq (c.cont.comp (continuous_const.prodMk continuous_id)) continuous_const) ?_
  intro w
  refine separate_smooth (ν := ν) hz (c.compact.continuous u w) (he u w) ?_ x
  intro b hb hc
  obtain ⟨w',hw'⟩ := hm w b hb hc
  rw [← hu w',CompactPair.formula]
  simp_rw [hw',map_smul,smul_eq_mul]

end BMSZ.Analysis.OpenCell.Induction
