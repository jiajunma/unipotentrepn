import CombUnipotent.Analysis.OpenCellGeometryKernelOrbit

/-! # The open-surjective averaging map for a line bundle on the intermediate quotient -/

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

variable [Group X] [IsTopologicalGroup X] [SigmaCompactSpace G] [BaireSpace Y₀]

set_option maxHeartbeats 600000 in
/-- No vector-valued tensor membership, rapid bound, or choice of scalar
extension operators is retained among the hypotheses. -/
theorem bundle_average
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
    (O : Orbit a X) (P : Kernel.Bundle pr I V)
    (hm : ∀ g h u, A (g*h) u = A g (A h u))
    (hk₀ : ∀ g k, a g O.o = O.b k O.o → ∃ L : U ≃ₗᵢ[ℝ] U, ∀ u, A g u = L u)
    (sep : ∀ f g, (∀ y, ev y f = ev y g) → f = g) (hin : P.Contains ev)
    (hs : ∀ (w : fixed M.δ) i (L : E →L[ℂ] ℂ),
      ContDiff ℝ ∞ (fun x ↦ L (M.fib.ev (P.lift i x) w.val)))
    (heq : ∀ (w : fixed M.δ) x y, pr x = pr y →
      M.fib.ev x w.val = P.C x y • M.fib.ev y w.val)
    (hl : ∀ i, ∃ (g : V → G) (x : V → X),
      (∀ z, pr (P.lift i z) = a (g z) (O.b (x z) O.o)) ∧ ContDiff ℝ ∞ (A ∘ g)) :
    ∃ ξ : Extension μ M, IsOpenMap ξ.map ∧ Function.Surjective ξ.map := by
  exact geometric_average he hA hd hb k d hk hc hdec hρ hK hdiag hχ hδ ev hval J hr ht pr ha
    o (O.slice o hm hk₀) (P.atlas ev sep hin) (fun w i ↦ hs w i.1)
    (fun w ↦ P.transition_eval sep hin _ (heq w)) (fun i ↦ hl i.1)

end BMSZ.Analysis.OpenCell.Induction
