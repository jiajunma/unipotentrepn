import CombUnipotent.Analysis.PositiveNativeLift

/-! # Theorem 6.15 and the unitary part of Theorem 10.9 from a single oscillator pair -/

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
  [IsTopologicalAddGroup U] (hf : DenseRange f)
  {α : Type*} {d : RadialPolynomial.Geometry D.coord α}
  (hb : QuotientDual.Bounded d a.kind.mult μ D.profile π J)

include F hπ hf hb

/-- Only the given dual pair is required. The compact extension used to
linearize the comparison factors is auxiliary to the positivity argument. -/
theorem single_6_15 {v : G' → Coord s.rank} {Z : Symplectic.Defining s v}
    (T : Symplectic.DualPair Z D.defining O) (hZ : Z.space.gradingSignature = (s.p,s.q))
    (hd : a.kind = s.kind.dual)
    (hs : a.kind.nu a.dim ≤ s.dim) (ho : a.kind.nu a.dim + a.kind.extra - s.dim < μ) :
    ∃ p' q' d, ∃ I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g))
      p' q' d, 0 < d ∧ OscillatorLift O π f I := by
  obtain ⟨L,p,q,hp,hq,hA⟩ := D.control hd hs ho hb
  let X := Symplectic.lastChart hd (T.frames hd) Z.data.identity
  have hm := D.measurable (O := O) dg F hπ L hA hf hp hq
  obtain ⟨p',q',d₀,hc,⟨I⟩⟩ := (D.data L dg).matrix_of_model hp hq hA X.op X.cont X.u X.v X.model hm
  exact ⟨p',q',d₀,I,hc,D.lift dg F hπ L hA I T hZ hf⟩

variable {H' : Type*} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
  [T2Space H'] [MeasurableSpace H'] [BorelSpace H']
  {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  {A' : ClassicalSpace V₁} {M' : A'.MatrixModel H'} (D' : Extension G' M' s)

/-- Even if the pairing was first obtained by an independent argument,
the projection, unitary form and reduced bound hold for that very pairing. -/
theorem single_specified (T : Symplectic.DualPair D'.defining D.defining O)
    (step : GrowthStep s a μ)
    {p' : Seminorm ℂ (CompletedTensor E (Analysis.Model l))}
    {q' : Seminorm ℂ (CompletedTensor U (Analysis.Model l))}
    {d₀ : ℝ}
    (I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g)) p' q' d₀) :
    OscillatorLift O π f I ∧
      ∃ m : ReducedBound I.form ((Symplectic.target O).onTensor E) D'.coord s.kind.mult
        (a.dim - s.kind.nu s.dim) D'.profile,
        ∀ h z, m.act h z = (Symplectic.target O).onQuotient I h z := by
  obtain ⟨hd,_,hs,ho,_⟩ := step.margins
  obtain ⟨L,p,q,hp,hq,hA⟩ := D.control hd ((ActualMargins.parity_extra s a hd).mpr hs) ho hb
  have hm := D.measurable (O := O) dg F hπ L hA hf hp hq
  let X := Oscillator.jointChart hd (T.frames hd)
  refine ⟨D.lift dg F hπ L hA I T D'.matched.signature hf,
    step.growth (D.data L dg) D'.hc I (Symplectic.target O) D'.coord hp hq hA
      X.op X.cont X.u X.v ?_ hm⟩
  intro h g y v
  change InModel _ _ _ _ _ _ _ _ (O.coeff (1,g) (O.move.left h y) v)
  rw [← O.move.first]
  exact X.model (h,g) y v

theorem single_10_9 (T : Symplectic.DualPair D'.defining D.defining O)
    (step : GrowthStep s a μ) :
    ∃ p' q' d, ∃ I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g))
      p' q' d, 0 < d ∧ OscillatorLift O π f I ∧
      ∃ m : ReducedBound I.form ((Symplectic.target O).onTensor E) D'.coord s.kind.mult
        (a.dim - s.kind.nu s.dim) D'.profile,
        ∀ h z, m.act h z = (Symplectic.target O).onQuotient I h z := by
  obtain ⟨hd,_,hs,ho,_⟩ := step.margins
  obtain ⟨p,q,z,I,hz,_⟩ := D.single_6_15 dg F hπ hf hb T D'.matched.signature hd
    ((ActualMargins.parity_extra s a hd).mpr hs) ho
  exact ⟨p,q,z,I,hz,D.single_specified dg F hπ hf hb D' T step I⟩

theorem single_bounded (T : Symplectic.DualPair D'.defining D.defining O)
    (step : GrowthStep s a μ) {β : Type*} (d' : RadialPolynomial.Geometry D'.coord β) :
    ∃ p' q' d, ∃ I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g))
      p' q' d, 0 < d ∧ OscillatorLift O π f I ∧
      QuotientDual.Bounded d' s.kind.mult (a.dim - s.kind.nu s.dim) D'.profile
        ((Symplectic.target O).onQuotient I) (Pairing.reduce I.form) := by
  obtain ⟨p,q,z,I,hz,h,m,_⟩ := D.single_10_9 dg F hπ hf hb D' T step
  exact ⟨p,q,z,I,hz,h,(QuotientDual.quotient_bound_iff (Symplectic.target O) I d'
    D'.hc.pos).mpr ⟨m⟩⟩

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
