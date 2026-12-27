import CombUnipotent.Analysis.OpenCellGeometryKernelWeak

/-! # The complete geometric averaging criterion -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory ContDiff Topology Real

variable {G H Y E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H Y F W χ ρ}

variable [MeasurableSpace G] {μ : Measure G} [MeasurableMul G] [μ.IsMulLeftInvariant]
  [SigmaFinite μ] [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W] [T2Space E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ F] [CompleteSpace F] [CompleteSpace E]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology W]
  [TopologicalSpace G] [T2Space G] [OpensMeasurableSpace G] [SecondCountableTopology G]
  [IsTopologicalGroup G] [T2Space F]
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  {X Y₀ I : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y₀] [T2Space Y₀]
  {a : G → Y₀ → Y₀}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable {K B ι Λ : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace B]
  [CompactSpace B] [Fintype Λ] {U Z : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {D : Coord n → ℝ} {α β ν : ℝ} {T : Cartan μ D} {A : G → U →L[ℝ] U}

set_option maxHeartbeats 600000 in
/-- No vector-valued tensor membership, rapid bound, or choice of scalar
extension operators is retained among the hypotheses. -/
theorem geometric_average
    (he : Expands T A) (hA : Continuous A)
    (hd : Density α β ν D) (hb : 0 ≤ β)
    (k : K → G) (d : Coord n → G) (hk : Continuous k) (hc : Continuous d)
    (hdec : ∀ g, ∃ u v, g = k u * d (T.coord g) * k v)
    (hρ : ∀ g h x, ρ (g*h) x = ρ g (ρ h x))
    (hK : Continuous (fun z : E × K ↦ ρ (k z.2) z.1))
    (hdiag : ∀ p : Seminorm ℂ E, Continuous p → ∃ (c : ℝ) (q : Seminorm ℂ E), Continuous q ∧
      ∀ t x, p (ρ (d t) x) ≤ q x * exp (c * mass t))
    (hχ : ∀ g, χ g * χ g = 1)
    (hδ : ∀ w, Continuous (fun g ↦ M.δ g w))
    (ev : Y → F →L[ℂ] ℂ) (hval : ∀ y f, ev y f = M.value f y)
    (J : ι → MatrixTest M B Z) (hr : MatrixTest.Restricts A J)
    (ht : WithSeminorms (fun i ↦ (J i).test))
    (pr : Y → Y₀) (ha : ∀ g y, pr (M.a g y) = a g (pr y))
    (o : OrthonormalBasis Λ ℝ U)
    (S : Slice a (radius o ∘ A) X) (P : Kernel.Atlas pr ev I V)
    (hs : ∀ (w : fixed M.δ) i (L : E →L[ℂ] ℂ),
      ContDiff ℝ ∞ (fun x ↦ L (M.fib.ev (P.lift i x) w.val)))
    (heq : ∀ (w : fixed M.δ) i y, P.α i y • M.fib.ev (P.lift i (P.z i (pr y))) w.val =
      P.cutoff i (pr y) • M.fib.ev y w.val)
    (hl : ∀ i, ∃ (g : V → G) (x : V → X),
      (∀ z, pr (P.lift i z) = a (g z) (S.base (x z))) ∧ ContDiff ℝ ∞ (A ∘ g)) :
    ∃ ξ : Extension μ M, IsOpenMap ξ.map ∧ Function.Surjective ξ.map := by
  have hm : Measurable (height A) := (continuous_const.add hA.norm).measurable
  have hg := he.moderate_of_diagonal hρ k d hK hdec hdiag
  obtain ⟨R⟩ := MatrixTest.rapid A ev J hval he hm hd hb hg (quadratic_unitary _ hχ) hr ht
  let : (uniformity W).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace W := UniformSpace.pseudoMetricSpace W
  have : UniformContinuousConstSMul ℂ W :=
    ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ W).uniformContinuous⟩
  obtain ⟨ξ⟩ := extension_of_rapid R hδ
  let kak := fun z : (K × K) × Coord n ↦ k z.1.1 * d z.2 * k z.1.2
  have hp := he.proper_radius kak (by unfold kak; fun_prop) (fun g ↦ by
    obtain ⟨u,v,hg⟩ := hdec g
    exact ⟨(u,v),hg.symm⟩) o hA
  refine ⟨ξ,ξ.open_of_atlas pr ha S hp ev hval P ?_ ?_⟩
  · intro w
    exact ⟨fun i ↦ Kernel.weak_smooth_continuous (hs w i),hs w,heq w⟩
  · intro i
    obtain ⟨g,x,h₁,h₂⟩ := hl i
    exact ⟨g,x,h₁,(smooth_radius o).comp h₂⟩

end BMSZ.Analysis.OpenCell.Induction
