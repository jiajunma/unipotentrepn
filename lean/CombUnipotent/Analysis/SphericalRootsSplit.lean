import CombUnipotent.Analysis.SphericalRootsRadial

/-! # Smooth oscillator splitting with the actual integral dimensions -/

noncomputable section
namespace BMSZ.Analysis.Positive
open RootDensity ActualExtension MeasureTheory

variable {G : Type*} [Group G] [MeasurableSpace G]
  [TopologicalSpace G] [OpensMeasurableSpace G]
  {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {dg : Measure G} {s a x y : Signature} {μ : ℝ}
  {π : Action G P} {τ : Action G Q}
  {X Z : Type*} {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {A : G → Pairing E U} {B : G → Pairing F V}
  {J : E →L⋆[ℂ] U} {L : F →L⋆[ℂ] V}
  {F₀ F₁ : Type*} [AddCommGroup F₀] [Module ℂ F₀] [TopologicalSpace F₀]
  [AddCommGroup F₁] [Module ℂ F₁] [TopologicalSpace F₁]
  [IsTopologicalAddGroup F₀] [IsTopologicalAddGroup F₁]

/-- Both oscillator estimates are imposed on the displayed classical
signatures. The second Hilbert action can be pulled back from the linear
symplectic group in the odd orthogonal case. -/
def SmoothFamily.ofPieces (D : Data dg a.kind a.rank a.dim s.dim μ) (pieces : Pieces s a x y)
    (hπ : ∀ z, Continuous (fun g ↦ π g z)) (hτ : ∀ z, Continuous (fun g ↦ τ g z))
    (S : Submodule ℂ Q)
    (input : X → E) (hi : DenseRange input)
    (u : Z → F₀) (v : S → F₁) (hu : DenseRange u) (hv : DenseRange v)
    (ι : F₁ →L[ℂ] Q) (hι : DenseRange ι) (he : ∀ y, ι (v y) = y)
    (T : CompletedTensor F₀ F₁ →L[ℂ] F) (hT : DenseRange T)
    (left : X → Z → P) (residual : G → Z → Z → ℂ)
    (hfirst : ∀ x x' z z' g, coeff π (left x z) (left x' z') g =
      A g (input x') (J (input x)) * residual g z z')
    (hosc : ∀ z z' (y y' : S) g, B g (T (pureTensor (u z') (v y')))
      (L (T (pureTensor (u z) (v y)))) = residual g z z' * coeff τ y y' g)
    {p : Seminorm ℂ E} {r : Seminorm ℂ U} (hA : CoeffBound A p r (D.U ∘ D.T.coord))
    {K₀ K₁ : Type*} [TopologicalSpace K₀] [CompactSpace K₀]
    [TopologicalSpace K₁] [CompactSpace K₁] {l₀ l₁ : ℕ}
    (A₀ : K₀ → Model l₀ →ₗ[ℝ] Model l₀) (A₁ : K₁ → Model l₁ →ₗ[ℝ] Model l₁)
    (hc₀ : Continuous fun t : Model l₀ × K₀ ↦ A₀ t.2 t.1)
    (hc₁ : Continuous fun t : Model l₁ × K₁ ↦ A₁ t.2 t.1)
    (hw₀ : ∀ z z', ∃ i j, ∀ g, InModel A₀ i j x.kind.mult a.dim x.dim
      (D.T.coord g) (0 : Coord 0) (residual g z z'))
    (hw₁ : ∀ z z' : S, ∃ i j, ∀ g, InModel A₁ i j y.kind.mult (linearSource a).dim y.dim
      (D.T.coord g) (0 : Coord 0) (coeff τ z z' g)) :
    SmoothFamily D π τ X Z A B J L := by
  refine (SmoothSplit.ofModel (K := ⊥) D hπ hτ S
    (fun _ ↦ Module.Finite.span_of_finite ℂ (Set.finite_range _))
    input hi u v hu hv ι hι he T hT left residual hfirst hosc hA A₀ A₁ hc₀ hc₁ ?_ ?_).forgetFinite
  · intro z z'
    obtain ⟨i,j,h⟩ := hw₀ z z'
    exact ⟨i,j,fun g ↦ ((pieces.models A₀ i j _ _).1).mp (h g)⟩
  · intro z z'
    obtain ⟨i,j,h⟩ := hw₁ z z'
    exact ⟨i,j,fun g ↦ ((pieces.models A₁ i j _ _).2).mp (h g)⟩

end BMSZ.Analysis.Positive
