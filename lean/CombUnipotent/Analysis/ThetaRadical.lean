import CombUnipotent.Analysis.ThetaGood
import CombUnipotent.Analysis.NativeChainQuotient
import CombUnipotent.Analysis.NativeLift

/-!
# The two Casselman--Wallach integral quotients in JAMS 6.12

The descending chain condition on an integral quotient follows from
the ascending chain condition on the other member of the pairing.
The full smooth lift enters this proof only through admissibility,
finite generation and analytic properties.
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

theorem full_admissible_acc (a : CasselmanWallach P.source π) :
    AdmissibleACC P.target (full P.ω π) :=
  ⟨P.full_admissible_of_good a, P.full_ascending_of_good a⟩

include b

/-- The reduced pairing is a contragredient pairing for every
continuous extension of the prescribed matrix integral. -/
theorem integral_duality :
    Contragredient P.target ((Symplectic.target P.ω).onQuotient I)
      ((Symplectic.target P.ω).onRight I) (Pairing.reduce I.form) :=
  P.dual_of_ascending I b (P.full_admissible_acc b.left)
    (P.full_admissible_acc b.right.conjugate)

/-- Both radical quotients, the open equivariant projection and the loss
attached to the given exponent, without invoking closure of the full lift. -/
theorem integral_quotients (hD : 0 < first S.sig A.sig μ)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J) :
    Projects P.ω I π ∧
    Contragredient P.target ((Symplectic.target P.ω).onQuotient I)
      ((Symplectic.target P.ω).onRight I) (Pairing.reduce I.form) ∧
    Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig μ) S.native.profile
      ((Symplectic.target P.ω).onQuotient I) (Pairing.reduce I.form) := by
  obtain ⟨hp, _, hm⟩ := P.prescribed_bound I b.left.strong hD hb
  exact ⟨hp, P.integral_duality I b, hm⟩

/-- Start with Definition 6.9. Use the same witness for the matrix
integral, both quotient maps and the corrected target bound. -/
theorem integral_of_convergent (m : Measure A.G) [m.IsHaarMeasure]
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
  obtain ⟨hp, hf⟩ := P.integral_quotients L b hD hb
  exact ⟨η, hD, hb, r, s, d, L, hd, hp, hf⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
