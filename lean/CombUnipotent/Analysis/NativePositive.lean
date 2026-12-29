import CombUnipotent.Analysis.NativeFirst
import CombUnipotent.Analysis.NativeConjugate
import CombUnipotent.Analysis.IntegralTenPrincipal
import CombUnipotent.Analysis.PositiveSingle

/-!
# Positivity on a prescribed integral quotient

First work directly with a smooth dual realized by an invariant form. Then
recover that model for an independent dual by compact admissibility and
Schwartz generation. In both versions the Haar normalization, the matrix
integral and the invariant form can be prescribed independently.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open MeasureTheory RootDensity Symplectic Heisenberg QuotientDual
open BMSZ.Analysis.Positive

attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))} {c : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c)

/-- Definition 6.14, including the type-dependent increment in (6.10). -/
def Overconvergent (S A : ClassicalGroup) (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) :=
  Convergent A.native.geometry A.sig.kind.mult (A.sig.kind.nu A.sig.dim + A.sig.kind.extra)
    S.sig.dim A.native.profile π J

variable (hs : A.sig.kind.nu A.sig.dim + A.sig.kind.extra ≤ S.sig.dim)
  (ho : Overconvergent S A π J)

omit [IsTopologicalAddGroup V] in
include ho in
theorem Overconvergent.ordinary :
    Convergent A.native.geometry A.sig.kind.mult (A.sig.kind.nu A.sig.dim)
      S.sig.dim A.native.profile π J := by
  obtain ⟨μ, hm, hb⟩ := ho
  have he : 0 ≤ A.sig.kind.extra := by cases A.sig.kind <;> norm_num [Kind.extra]
  exact ⟨μ, by linarith, hb⟩

namespace SchrödingerPair

include hs ho

/-- This holds for the integral already supplied by 6.11, even when the
overconvergence witness is different from the exponent used to build it. -/
theorem positive (hπ : ∀ x, Continuous fun g ↦ π g x) {f : E →L⋆[ℂ] V} (hf : DenseRange f)
    (hF : UnitaryForm (fun g ↦ π g) (realize J f)) : OscillatorLift P.ω π f I := by
  obtain ⟨μ, hm, hb⟩ := ho
  obtain ⟨L, _, _, _, _, hA⟩ := A.native.control P.dual
    ((ActualMargins.parity_extra S.sig A.sig P.dual).mpr hs) hm hb
  exact A.native.lift dg hF hπ L hA I P.model S.native.matched.signature hf

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [PolynormableSpace ℂ V] [FirstCountableTopology V]
  (he : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _))
  (hv : @CompleteSpace V (IsTopologicalAddGroup.rightUniformSpace _))
  (b : QuotientDual.Paired π σ J)
  (ha : Admissible A.dk A.native.K.subtype π)
  (a : SchwartzGenerated A.dg (RadialGrowth.weight A.native.coord) A.native.K.subtype π)
  (d : SchwartzGenerated A.dg (RadialGrowth.weight A.native.coord) A.native.K.subtype σ)

include he hv b ha a d

/-- Realize any given invariant inner product, and obtain its normalization
on the two completed tensors and on the quotient by the left radical. -/
theorem positive_form {F : Form E} (hF : UnitaryForm (fun g ↦ π g) F) :
    ∃ f : E ≃L⋆[ℂ] V, realize J f.toContinuousLinearMap = F ∧
      (∀ g x, f (π g x) = σ g (f x)) ∧ OscillatorLift P.ω π f.toContinuousLinearMap I := by
  have := A.σfinite
  obtain ⟨f, hf, hσ⟩ := b.realization hF he hv continuous_subtypeVal ha a d
  refine ⟨f, hf, hσ, P.positive I hs ho a.strong f.surjective.denseRange ?_⟩
  rwa [hf]

/-- Unitarizability as an existence assertion on the original Fréchet
quotient, including the zero quotient. -/
theorem unitary_quotient (h : ∃ F, UnitaryForm (fun g ↦ π g) F) :
    ∃ H, UnitaryForm (fun g ↦ (Symplectic.target P.ω).onQuotient I g) H := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨_, _, _, lift⟩ := P.positive_form I hs ho he hv b ha a d hF
  obtain ⟨H, hH, _⟩ := lift.form
  exact ⟨H, hH⟩

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
