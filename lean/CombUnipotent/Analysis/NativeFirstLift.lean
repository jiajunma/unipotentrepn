import CombUnipotent.Analysis.NativeAscending
import CombUnipotent.Analysis.NativeLift

/-!
# The two integral radicals and corrected Proposition 6.12

The left and right quotients give each other the descending chain
condition. This proof applies to the integral in (6.7) with its own
Haar normalization. It uses no closure input for arbitrary full lifts.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open MeasureTheory QuotientDual RootDensity Symplectic Heisenberg
open Symplectic.Two ActualMargins

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))} {c μ : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun h ↦ P.ω.coeff (1,h)) p q c)
  (b : Contragredient P.source π σ J)

include b

/-- The categorical identification in the proof of JAMS 6.12, for any
continuous extension of the integral over the given source group. -/
theorem integral_contragredient :
    Contragredient P.target ((Symplectic.target P.ω).onQuotient I)
      ((Symplectic.target P.ω).onRight I) (Pairing.reduce I.form) :=
  P.dual_of_ascending I b (P.full_ascending b.left) (P.full_ascending b.right.conjugate)

/-- Corrected Proposition 6.12. Keep the witness of convergence fixed
through the quotient and the bound, including the endpoint of zero loss. -/
theorem proposition_6_12_intrinsic (hD : 0 < first S.sig A.sig μ)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J) :
    Projects P.ω I π ∧
    Contragredient P.target ((Symplectic.target P.ω).onQuotient I)
      ((Symplectic.target P.ω).onRight I) (Pairing.reduce I.form) ∧
    Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig μ) S.native.profile
      ((Symplectic.target P.ω).onQuotient I) (Pairing.reduce I.form) := by
  obtain ⟨hp, _, hm⟩ := P.prescribed_bound I b.left.strong hD hb
  exact ⟨hp, P.integral_contragredient I b, hm⟩

/-- Starting from Definition 6.9, construct the integral, the projection
and the mutually contragredient radical quotients with the corrected bound. -/
theorem convergent_quotient (m : Measure A.G) [m.IsHaarMeasure]
    (h : Convergent A.native.geometry A.sig.kind.mult (A.sig.kind.nu A.sig.dim)
      S.sig.dim A.native.profile π J) :
    ∃ η, 0 < first S.sig A.sig η ∧
      Bounded A.native.geometry A.sig.kind.mult η A.native.profile π J ∧
      ∃ r s d, ∃ L : MatrixIntegral m (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) r s d,
        0 < d ∧ Projects P.ω L π ∧
        Contragredient P.target ((Symplectic.target P.ω).onQuotient L)
          ((Symplectic.target P.ω).onRight L) (Pairing.reduce L.form) ∧
        Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig η) S.native.profile
          ((Symplectic.target P.ω).onQuotient L) (Pairing.reduce L.form) := by
  obtain ⟨η, hD, hb, r, s, d, L, hd, _⟩ := P.integral m b.left.strong h
  exact ⟨η, hD, hb, r, s, d, L, hd, P.proposition_6_12_intrinsic L b hD hb⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
