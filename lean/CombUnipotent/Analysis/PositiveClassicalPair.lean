import CombUnipotent.Analysis.PositiveOrthogonalSum

/-! # Theorem 6.15 and the unitary growth step from Heisenberg covariance -/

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
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  {π : G →* (E →L[ℂ] E)} {J : Pairing E U} {f : E →L⋆[ℂ] U}
  (F : UnitaryForm (fun g ↦ π g) (realize J f)) (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hf : DenseRange f)
  {O : Oscillator (G' × G) l}
  {X Y : Type*} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
  {B : Oscillator (G × X) b} {C : Oscillator (Y × G) c}
  {r : X → Coord (Symplectic.oppositeSignature x).rank} {u : Y → Coord y.rank}
  {X₀ : Symplectic.Defining (Symplectic.oppositeSignature x) r} {Y₀ : Symplectic.Defining y u}
  (P : Pieces s a x y)
  (V : Symplectic.DualPair D.defining X₀ B) (W : Symplectic.DualPair Y₀ D.defining C)
  {α : Type*} {d : RadialPolynomial.Geometry D.coord α}
  (hb : QuotientDual.Bounded d a.kind.mult μ D.profile π J)

include F hπ hf P V W hb

/-- The positive quotient without a comparison representation, an assumed
Schwartz action identity or any matching of scalar normalizations. -/
theorem orthogonal_6_15 {v : G' → Coord s.rank} {Z : Symplectic.Defining s v}
    (T : Symplectic.DualPair Z D.defining O)
    (Sum : Symplectic.OrthogonalSum Z.space X₀.space Y₀.space)
    (hs : a.kind.nu a.dim ≤ s.dim) (ho : a.kind.nu a.dim + a.kind.extra - s.dim < μ) :
    ∃ p' q' d, ∃ I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g))
      p' q' d, 0 < d ∧ OscillatorLift O π f I := by
  obtain ⟨L,p,q,hp,hq,hA⟩ := D.control P.dual hs ho hb
  obtain ⟨χ,⟨R⟩⟩ := T.splitSource V W Sum
  have h := mults P
  exact D.oscillator_6_15 dg F hπ hf P R L hp hq hA
    (Oscillator.phaseChart χ (V.residualChart h.1)) (W.restrictChart h.2)
    (Symplectic.lastChart P.dual (T.frames P.dual) Z.data.identity)

variable {H' : Type*} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
  [T2Space H'] [MeasurableSpace H'] [BorelSpace H']
  {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  {A' : ClassicalSpace V₁} {M' : A'.MatrixModel H'} (D' : Extension G' M' s)

/-- The same target action on the same quotient, including the reduced bound. -/
theorem orthogonal_10_9 (T : Symplectic.DualPair D'.defining D.defining O)
    (Sum : Symplectic.OrthogonalSum D'.defining.space X₀.space Y₀.space)
    (step : GrowthStep s a μ) :
    ∃ p' q' d, ∃ I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g))
      p' q' d, 0 < d ∧ OscillatorLift O π f I ∧
      ∃ m : ReducedBound I.form ((Symplectic.target O).onTensor E) D'.coord s.kind.mult
        (a.dim - s.kind.nu s.dim) D'.profile,
        ∀ h z, m.act h z = (Symplectic.target O).onQuotient I h z := by
  obtain ⟨hd,_,hs,ho,_⟩ := step.margins
  obtain ⟨L,p,q,hp,hq,hA⟩ := D.control hd ((ActualMargins.parity_extra s a hd).mpr hs) ho hb
  obtain ⟨χ,⟨R⟩⟩ := T.splitSource V W Sum
  have h := mults P
  exact D.oscillator_10_9 dg F hπ hf P R L hp hq hA
    (Oscillator.phaseChart χ (V.residualChart h.1)) (W.restrictChart h.2) D' step
    (Oscillator.jointChart hd (T.frames hd))

/-- The polynomial formulation of the estimate on the smooth paired quotient. -/
theorem orthogonal_bounded (T : Symplectic.DualPair D'.defining D.defining O)
    (Sum : Symplectic.OrthogonalSum D'.defining.space X₀.space Y₀.space)
    (step : GrowthStep s a μ) {β : Type*} (d' : RadialPolynomial.Geometry D'.coord β) :
    ∃ p' q' d, ∃ I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g))
      p' q' d, 0 < d ∧ OscillatorLift O π f I ∧
      QuotientDual.Bounded d' s.kind.mult (a.dim - s.kind.nu s.dim) D'.profile
        ((Symplectic.target O).onQuotient I) (Pairing.reduce I.form) := by
  obtain ⟨p,q,z,I,hz,h,m,_⟩ := D.orthogonal_10_9 dg F hπ hf P V W hb D' T Sum step
  exact ⟨p,q,z,I,hz,h,(QuotientDual.quotient_bound_iff (Symplectic.target O) I d'
    D'.hc.pos).mpr ⟨m⟩⟩

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
