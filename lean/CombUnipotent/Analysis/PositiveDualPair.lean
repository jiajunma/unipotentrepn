import CombUnipotent.Analysis.PositiveOscillatorCharts

/-! # The positive quotient for genuine or linear oscillator pairs, with their actual source -/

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
  {B : Oscillator (X × G) b} {C : Oscillator (Y × G) c}
  {r : X → Coord x.rank} {u : Y → Coord y.rank}
  {X₀ : Symplectic.Defining x r} {Y₀ : Symplectic.Defining y u}
  (P : Pieces s a x y)
  (R : Oscillator.Restriction O B.second C.second)
  (V : Symplectic.DualPair X₀ D.defining B) (W : Symplectic.DualPair Y₀ D.defining C)
  {α : Type*} {d : RadialPolynomial.Geometry D.coord α}
  (hb : QuotientDual.Bounded d a.kind.mult μ D.profile π J)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [dg.IsHaarMeasure] in
include P in
theorem mults : x.kind.mult = a.kind.mult ∧ y.kind.mult = a.kind.mult := by
  have h := (linearSource_invariants a).2.2.1
  rw [P.source.1,Kind.dual_mult] at h
  exact ⟨by rw [P.first,P.dual,Kind.dual_mult],h⟩

include F hπ hf P R V W hb

theorem dualPair_6_15 {v : G' → Coord s.rank} {Z : Symplectic.Defining s v}
    (T : Symplectic.DualPair Z D.defining O)
    (hs : a.kind.nu a.dim ≤ s.dim) (ho : a.kind.nu a.dim + a.kind.extra - s.dim < μ) :
    ∃ p' q' d, ∃ I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g))
      p' q' d, 0 < d ∧ OscillatorLift O π f I := by
  obtain ⟨L,p,q,hp,hq,hA⟩ := D.control P.dual hs ho hb
  have h := mults P
  exact D.oscillator_6_15 dg F hπ hf P R L hp hq hA
    (V.restrictChart h.1) (W.restrictChart h.2)
    (Symplectic.lastChart P.dual (T.frames P.dual) Z.data.identity)

variable {H' : Type*} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
  [T2Space H'] [MeasurableSpace H'] [BorelSpace H']
  {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  {A' : ClassicalSpace V₁} {M' : A'.MatrixModel H'} (D' : Extension G' M' s)

theorem dualPair_10_9 (T : Symplectic.DualPair D'.defining D.defining O)
    (step : GrowthStep s a μ) :
    ∃ p' q' d, ∃ I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g))
      p' q' d, 0 < d ∧ OscillatorLift O π f I ∧
      ∃ m : ReducedBound I.form ((Symplectic.target O).onTensor E) D'.coord s.kind.mult
        (a.dim - s.kind.nu s.dim) D'.profile,
        ∀ h z, m.act h z = (Symplectic.target O).onQuotient I h z := by
  obtain ⟨hd,_,hs,ho,_⟩ := step.margins
  obtain ⟨L,p,q,hp,hq,hA⟩ := D.control hd ((ActualMargins.parity_extra s a hd).mpr hs) ho hb
  have h := mults P
  exact D.oscillator_10_9 dg F hπ hf P R L hp hq hA
    (V.restrictChart h.1) (W.restrictChart h.2) D' step
    (Oscillator.jointChart hd (T.frames hd))

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
