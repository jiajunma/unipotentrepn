import CombUnipotent.Analysis.OpenCellGeometryKernelCover

/-! # The open-cell quotient from scalar charts, without a vector kernel theorem -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory ContDiff

variable {G H Y E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H Y F W χ ρ}

variable [MeasurableSpace G] {μ : Measure G} [MeasurableMul G] [μ.IsMulLeftInvariant]
  [SigmaFinite μ] [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W] [T2Space E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ F] [CompleteSpace F] [CompleteSpace E]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology W]
  [TopologicalSpace G] [T2Space G] [OpensMeasurableSpace G]
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  {X Y₀ I : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y₀] [T2Space Y₀]
  {a : G → Y₀ → Y₀} {t : G → ℝ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Scalar extension by localized chart functions and weak smoothness of fixed
sections suffice. All tensor membership and topology assertions are derived. -/
theorem Extension.open_of_atlas (d : Extension μ M)
    (pr : Y → Y₀) (ha : ∀ g y, pr (M.a g y) = a g (pr y))
    (S : Slice a t X) (ht : IsProperMap t)
    (ev : Y → F →L[ℂ] ℂ) (hval : ∀ y f, ev y f = M.value f y)
    (P : Kernel.Atlas pr ev I V)
    (hP : ∀ w : fixed M.δ, P.Section (fun y ↦ M.fib.ev y w.val))
    (hc : ∀ i, ∃ (g : V → G) (x : V → X),
      (∀ z, pr (P.lift i z) = a (g z) (S.base (x z))) ∧
      ContDiff ℝ ∞ (fun z ↦ t (g z))) :
    IsOpenMap d.map ∧ Function.Surjective d.map := by
  obtain ⟨r,b,_,hr,hb,_,_,hk,h⟩ := S.profile μ ht
  have h₁ (y) : (∫ g, b (r (pr (M.a g y))) ∂μ) = 1 := by
    simp only [ha]
    exact (h _).2
  have h₂ (i) : ContDiff ℝ ∞ (fun z ↦ (b (r (pr (P.lift i z))) : ℂ)) := by
    obtain ⟨g,x,hg,hx⟩ := hc i
    simp only [hg,hr]
    exact Complex.ofRealCLM.contDiff.comp (hb.comp hx)
  let T := fun y ↦ (M.fib.ev y).comp d.ι
  have he (y v f) : T y (pureTensor v f) = ev y f • v := by
    rw [hval,show T y (pureTensor v f) = M.fib.ev y (d.ι (pureTensor v f)) from rfl,
      d.pure,M.pure]
  have hs := d.surjective_of_products (κ := fun y ↦ b (r (pr y))) h₁ fun w ↦
    P.compact_lift he (hP w) (fun y ↦ (b (r y) : ℂ)) h₂ (hk.comp_left Complex.ofReal_zero)
  exact ⟨d.open_of_onto hs,hs⟩

end BMSZ.Analysis.OpenCell.Induction
