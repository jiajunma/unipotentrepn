import CombUnipotent.Analysis.PositivePullDown

/-! # The invariant form and the equivariant projection for a specified Haar integral -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open RootDensity MeasureTheory MeasureTheory.Measure Heisenberg ActualExtension

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]
  {V₀ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [FiniteDimensional ℂ V₀]
  {A : ClassicalSpace V₀} {M : A.MatrixModel H} {a s x y : Signature} {μ : ℝ}
  [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (dg : Measure G) [dg.IsHaarMeasure]
  (D : Extension G M a)
  {G' : Type*} [Group G'] [TopologicalSpace G']
  {b c l : ℕ}
  {E U : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  {π : G →* (E →L[ℂ] E)} {J : Pairing E U} {f : E →L⋆[ℂ] U}
  (F : UnitaryForm (fun g ↦ π g) (realize J f)) (hπ : ∀ x, Continuous fun g ↦ π g x)

  {O : Oscillator (G' × G) l}
  (L : Control a s μ)
  {p : Seminorm ℂ E} {q : Seminorm ℂ U}
  (hA : CoeffBound (Symplectic.coefficients π J) p q (L.U ∘ D.coord))
  {P₀ : Seminorm ℂ (CompletedTensor E (Analysis.Model l))}
  {Q₀ : Seminorm ℂ (CompletedTensor U (Analysis.Model l))}
  {d₀ : ℝ}
  (I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g)) P₀ Q₀ d₀)
  {v : G' → Coord s.rank} {Z : Symplectic.Defining s v}
  (T : Symplectic.DualPair Z D.defining O)
  (hZ : Z.space.gradingSignature = (s.p,s.q))

variable (hf : DenseRange f) (hp : Continuous p) (hq : Continuous q) [IsTopologicalAddGroup U]

include F hπ hf hp hq hA in
omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [dg.IsHaarMeasure]
    [IsTopologicalGroup H] [T2Space H] [MeasurableSpace H] [BorelSpace H] in
theorem measurable (w y u v) :
    AEStronglyMeasurable (fun g ↦ Symplectic.coefficients π J g w u * O.coeff (1,g) y v) dg := by
  have hc : Continuous (fun g ↦ O.coeff (1,g) y v) :=
    (O.coeff_continuous y v).comp (continuous_const.prodMk continuous_id)
  simp only [mul_comm _ (O.coeff _ _ _)]
  refine measurable_times (i := id) denseRange_id hf hp hq hA _ ?_ w u
  intro x z
  exact (hc.mul (F.continuous.comp (continuous_const.prodMk (hπ x)))).aestronglyMeasurable

include F hπ hf hA T hZ in
theorem lift : OscillatorLift O π f I := by
  have := D.inv dg
  have : dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self dg]; infer_instance
  have hd := CompletedTensor.conjMap_dense f (TensorIdentification.conjugation (l := l)) hf conjugation_dense
  have hpos := D.positive dg F hπ L hA I T hZ
  let U₀ := Symplectic.target O
  exact OscillatorLift.ofForm (realize_ker I.continuous_form hd hpos)
    (unitary_on_bilinear I.continuous_form hd hpos (fun h ↦ U₀.onTensor E h)
      (fun h ↦ U₀.onQuotient I h) (U₀.realize_invariant I f _ O.bar_target) (U₀.onQuotient_mk I))
    (fun _ _ ↦ rfl)

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
