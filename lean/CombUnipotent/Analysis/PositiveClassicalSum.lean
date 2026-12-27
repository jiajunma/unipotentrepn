import CombUnipotent.Analysis.PositiveClassification

/-! # Theorem 6.15 and the unitary growth step from the actual signatures -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Heisenberg RootDensity ActualExtension

variable {G H X Y : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group X] [TopologicalSpace X] [Group Y] [TopologicalSpace Y]
  {l b c : ℕ} {O : Oscillator (H × G) l} {B : Oscillator (G × X) b} {C : Oscillator (Y × G) c}
  {s a x y : Signature} {v : H → Coord s.rank} {t : G → Coord a.rank}
  {r : X → Coord (oppositeSignature x).rank} {u : Y → Coord y.rank}
  {S : Defining s v} {D : Defining a t}
  {X₀ : Defining (oppositeSignature x) r} {Y₀ : Defining y u}

theorem DualPair.orthogonalSum (T : DualPair S D O) (V : DualPair D X₀ B) (W : DualPair Y₀ D C)
    (P : Pieces s a x y) (hS : S.space.gradingSignature = (s.p,s.q))
    (hx : X₀.space.gradingSignature = (x.q,x.p)) (hy : Y₀.space.gradingSignature = (y.p,y.q)) :
    Nonempty (OrthogonalSum S.space X₀.space Y₀.space) := by
  apply Classification.orthogonal
  · exact T.howe.symm.ε_eq.trans V.howe.ε_eq.symm
  · exact T.howe.symm.ε_eq.trans W.howe.symm.ε_eq.symm
  · exact T.howe.symm.d_eq.trans V.howe.d_eq.symm
  · exact T.howe.symm.d_eq.trans W.howe.symm.d_eq.symm
  · rw [hx,hy,hS]; exact P.p
  · rw [hx,hy,hS]; exact P.q

end BMSZ.Analysis.Symplectic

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

theorem classical_6_15 {v : G' → Coord s.rank} {Z : Symplectic.Defining s v}
    (T : Symplectic.DualPair Z D.defining O)
    (hZ : Z.space.gradingSignature = (s.p,s.q))
    (hx : X₀.space.gradingSignature = (x.q,x.p)) (hy : Y₀.space.gradingSignature = (y.p,y.q))
    (hs : a.kind.nu a.dim ≤ s.dim) (ho : a.kind.nu a.dim + a.kind.extra - s.dim < μ) :
    ∃ p' q' d, ∃ I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g))
      p' q' d, 0 < d ∧ OscillatorLift O π f I := by
  obtain ⟨e⟩ := T.orthogonalSum V W P hZ hx hy
  exact D.orthogonal_6_15 dg F hπ hf P V W hb T e hs ho

variable {H' : Type*} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
  [T2Space H'] [MeasurableSpace H'] [BorelSpace H']
  {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  {A' : ClassicalSpace V₁} {M' : A'.MatrixModel H'} (D' : Extension G' M' s)

theorem classical_10_9 (T : Symplectic.DualPair D'.defining D.defining O)
    (hx : X₀.space.gradingSignature = (x.q,x.p)) (hy : Y₀.space.gradingSignature = (y.p,y.q))
    (step : GrowthStep s a μ) :
    ∃ p' q' d, ∃ I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g))
      p' q' d, 0 < d ∧ OscillatorLift O π f I ∧
      ∃ m : ReducedBound I.form ((Symplectic.target O).onTensor E) D'.coord s.kind.mult
        (a.dim - s.kind.nu s.dim) D'.profile,
        ∀ h z, m.act h z = (Symplectic.target O).onQuotient I h z := by
  obtain ⟨e⟩ := T.orthogonalSum V W P D'.matched.signature hx hy
  exact D.orthogonal_10_9 dg F hπ hf P V W hb D' T e step

theorem classical_bounded (T : Symplectic.DualPair D'.defining D.defining O)
    (hx : X₀.space.gradingSignature = (x.q,x.p)) (hy : Y₀.space.gradingSignature = (y.p,y.q))
    (step : GrowthStep s a μ) {β : Type*} (d' : RadialPolynomial.Geometry D'.coord β) :
    ∃ p' q' d, ∃ I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g))
      p' q' d, 0 < d ∧ OscillatorLift O π f I ∧
      QuotientDual.Bounded d' s.kind.mult (a.dim - s.kind.nu s.dim) D'.profile
        ((Symplectic.target O).onQuotient I) (Pairing.reduce I.form) := by
  obtain ⟨e⟩ := T.orthogonalSum V W P D'.matched.signature hx hy
  exact D.orthogonal_bounded dg F hπ hf P V W hb D' T e step d'

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
