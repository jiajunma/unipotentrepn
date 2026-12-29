import CombUnipotent.Analysis.NativePositive
import CombUnipotent.Analysis.NativeBar
import CombUnipotent.Analysis.NativeAdmissible

/-!
# JAMS Theorem 6.15 in the conjugate model

An invariant inner product makes the conjugate Fréchet representation a
contragredient in the sense of page 34. Test Definition 6.14 in this
model. The conclusion concerns the quotient of the bilinear integral
itself. The comparison with an independently paired globalization is
separate and refers to that globalization's original pairing.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open MeasureTheory RootDensity Symplectic Heisenberg QuotientDual
open BMSZ.Analysis.Positive Moment.Cycle.Stabilizer.FamilyBounds Bar

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : A.G →* (E →L[ℂ] E)} {F : Form E}
  (dg : Measure A.G) [dg.IsHaarMeasure]
  (hs : A.sig.kind.nu A.sig.dim + A.sig.kind.extra ≤ S.sig.dim)

namespace SchrödingerPair

variable (a : CasselmanWallach P.source π) (hF : UnitaryForm (fun g ↦ π g) F)
  (ho : Overconvergent S A π (conjugatePair F))

include hs a hF ho

/-- The inner product on any prescribed integral quotient has exactly
the integrated coefficients of the given inner products on pure tensors. -/
theorem integrated_form
    {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
    {q : Seminorm ℂ (CompletedTensor (Bar E) (Model P.dim))} {c : ℝ}
    (I : MatrixIntegral dg (coefficients π (conjugatePair F))
      (fun g ↦ P.ω.coeff (1,g)) p q c) :
    ∃ H, UnitaryForm (fun g ↦ (Symplectic.target P.ω).onQuotient I g) H ∧
      ∀ x y u v, H (I.form.ker.mkQ (pureTensor x y)) (I.form.ker.mkQ (pureTensor u v)) =
        ∫ g, F x (π g u) * P.ω.coeff (1,g) v (bar y) ∂dg := by
  have l := P.positive I hs ho a.strong (f := toBar) Bar.onto.denseRange hF
  obtain ⟨H, hH, _, he⟩ := l.form
  exact ⟨H, hH, he⟩

/-- The hypotheses are the dimension bound (6.10), a Casselman–Wallach
source, an invariant inner product and overconvergence. No choices of
exponent, completion, dense realization or matrix integral are needed. -/
theorem theorem_6_15 :
    Contragredient P.source π (conjugateAction π) (conjugatePair F) ∧
    ∃ p q c, ∃ I : MatrixIntegral dg (coefficients π (conjugatePair F))
      (fun g ↦ P.ω.coeff (1,g)) p q c, 0 < c ∧ Projects P.ω I π ∧
      ∃ H, UnitaryForm (fun g ↦ (Symplectic.target P.ω).onQuotient I g) H := by
  obtain ⟨_, _, _, _, _, _, I, hc, hp, _⟩ := P.integral dg a.strong ho.ordinary
  obtain ⟨H, hH, _⟩ := P.integrated_form dg hs a hF ho I
  exact ⟨a.unitary_dual hF, _, _, _, I, hc, hp, H, hH⟩

end SchrödingerPair

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}

include hs in
/-- Comparison in a prescribed contragredient. Only the two Schwartz
generation properties enter in addition to the category and the pairing.
Compact admissibility follows from the algebraic chain condition. -/
theorem SchrödingerPair.independent_dual
    (b : Contragredient P.source π σ J)
    (a : Generated A.dg (Rapid A.dg (RadialGrowth.weight A.native.coord))
      π (FiniteOrbit A.native.K.subtype π))
    (d : Generated A.dg (Rapid A.dg (RadialGrowth.weight A.native.coord))
      σ (FiniteOrbit A.native.K.subtype σ))
    (h : ∃ F, UnitaryForm (fun g ↦ π g) F) (ho : Overconvergent S A π J)
    {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
    {q : Seminorm ℂ (CompletedTensor V (Model P.dim))} {c : ℝ}
    (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c) :
    ∃ H, UnitaryForm (fun g ↦ (Symplectic.target P.ω).onQuotient I g) H := by
  have := b.left.poly
  have := b.right.poly
  have := b.left.count
  have := b.right.count
  refine P.unitary_quotient I hs ho b.left.complete b.right.complete b.pairing b.left.admissible
    ⟨b.left.strong, ?_, a⟩ ⟨b.right.strong, ?_, d⟩ h
  · intro x p hp
    obtain ⟨n, q, _, hq⟩ := b.left.growth p hp
    exact ⟨n, q x, fun g ↦ by rw [mul_comm]; exact hq g x⟩
  intro x p hp
  obtain ⟨n, q, _, hq⟩ := b.right.growth p hp
  exact ⟨n, q x, fun g ↦ by rw [mul_comm]; exact hq g x⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
