import CombUnipotent.Analysis.PositiveRealRallis

/-!
# Building the positivity input from the two smooth oscillator models

Growth and measurability of the two families of coefficients follow
from the Cartan normal forms, the input coefficient estimate and
strong continuity. Smooth and Hilbert density are kept distinct.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

variable {G : Type*} [Group G] [MeasurableSpace G]
  [TopologicalSpace G] [OpensMeasurableSpace G]
  {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {dg : Measure G} {s : Kind} {n d N : ℕ} {μ : ℝ}
  {K : Subgroup G} {π : Action G P} {τ : Action G Q}
  {X Z : Type*} {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {A : G → Pairing E U} {B : G → Pairing F V}
  {J : E →L⋆[ℂ] U} {L : F →L⋆[ℂ] V}
  {F₀ F₁ : Type*} [AddCommGroup F₀] [Module ℂ F₀] [TopologicalSpace F₀]
  [AddCommGroup F₁] [Module ℂ F₁] [TopologicalSpace F₁]
  [IsTopologicalAddGroup F₀] [IsTopologicalAddGroup F₁]

theorem measurable_coeff (h : ∀ z, Continuous (fun g ↦ π g z)) (x y : P) :
    Measurable (coeff π x y) :=
  (show Continuous (coeff π x y) from continuous_const.inner (h y)).measurable

omit [IsTopologicalAddGroup F₁] in
/-- A dense map from the smooth vectors into the Hilbert space transfers
density in this direction. -/
theorem dense_hilbert {S : Submodule ℂ Q} (b : S → F₁) (hb : DenseRange b)
    (i : F₁ →L[ℂ] Q) (hi : DenseRange i) (he : ∀ y, i (b y) = y) :
    Dense (S : Set Q) := by
  apply (show Dense (Set.range (i ∘ b)) from hi.comp hb i.continuous).mono
  rintro _ ⟨y,rfl⟩
  rw [Function.comp_apply,he]
  exact y.prop

/-- The map T is the smooth oscillator tensor splitting in the direction
from the two factors to the original oscillator. Dense range suffices. -/
def SmoothSplit.ofModel (D : Data dg s n d N μ)
    (hπ : ∀ z, Continuous (fun g ↦ π g z)) (hτ : ∀ z, Continuous (fun g ↦ τ g z))
    (S : Submodule ℂ Q) (hfin : ∀ y : S, KFinite K τ y)
    (input : X → E) (hi : DenseRange input)
    (a : Z → F₀) (b : S → F₁) (ha : DenseRange a) (hb : DenseRange b)
    (ι : F₁ →L[ℂ] Q) (hι : DenseRange ι) (he : ∀ y, ι (b y) = y)
    (T : CompletedTensor F₀ F₁ →L[ℂ] F) (hT : DenseRange T)
    (left : X → Z → P) (residual : G → Z → Z → ℂ)
    (hfirst : ∀ x x' z z' g, coeff π (left x z) (left x' z') g =
      A g (input x') (J (input x)) * residual g z z')
    (hosc : ∀ z z' (y y' : S) g, B g (T (pureTensor (a z') (b y')))
      (L (T (pureTensor (a z) (b y)))) = residual g z z' * coeff τ y y' g)
    {p : Seminorm ℂ E} {r : Seminorm ℂ U} (hA : CoeffBound A p r (D.U ∘ D.T.coord))
    {K₀ K₁ : Type*} [TopologicalSpace K₀] [CompactSpace K₀]
    [TopologicalSpace K₁] [CompactSpace K₁] {l₀ l₁ : ℕ}
    (A₀ : K₀ → Model l₀ →ₗ[ℝ] Model l₀) (A₁ : K₁ → Model l₁ →ₗ[ℝ] Model l₁)
    (hc₀ : Continuous fun t : Model l₀ × K₀ ↦ A₀ t.2 t.1)
    (hc₁ : Continuous fun t : Model l₁ × K₁ ↦ A₁ t.2 t.1)
    (hw₀ : ∀ z z', ∃ u v, ∀ g, InModel A₀ u v s.mult d (N - cut s d)
      (D.T.coord g) (0 : Coord 0) (residual g z z'))
    (hw₁ : ∀ y y' : S, ∃ u v, ∀ g, InModel A₁ u v s.mult d (cut s d)
      (D.T.coord g) (0 : Coord 0) (coeff τ y y' g)) :
    SmoothSplit D K π τ X Z A B J L where
  S := S
  denseS := dense_hilbert b hb ι hι he
  finite := hfin
  input := input
  denseInput := hi
  osc z y := T (pureTensor (a z) (b y))
  denseOsc := dense_tensor_image a b ha hb T hT
  left := left
  residual := residual
  inputProduct := hfirst
  oscProduct := hosc
  first x x' z z' := by
    obtain ⟨u,v,h⟩ := hw₀ z z'
    exact D.first_model A₀ hc₀ u v (π := fun g ↦ A g (input x') (J (input x)))
      (ω := fun g ↦ residual g z z') (measurable_coeff hπ _ _) (hfirst x x' z z')
      (mul_nonneg (apply_nonneg p _) (apply_nonneg r _))
      (fun g ↦ hA g (input x') (J (input x))) h
  last y y' := by
    obtain ⟨u,v,h⟩ := hw₁ y y'
    exact D.last_model A₁ hc₁ u v (measurable_coeff hτ _ _) h

end BMSZ.Analysis.Positive
