import CombUnipotent.Analysis.SharpTrivial
import CombUnipotent.Analysis.IntegralTenSingle

/-!
# The trivial input of JAMS Example 6.10

The exponent is chosen before constructing an integral. The non-metaplectic
condition belongs to genuineness, not to the estimate of a scalar coefficient.
-/

noncomputable section
namespace BMSZ.Analysis.Sharp

open RootDensity ActualMargins SectionTen.InductionStep Symplectic Heisenberg
open QuotientDual Symplectic.Two

/-- The scalar product pairing between the two trivial lines is invariant
and separates both factors. It is bilinear over the complex numbers. -/
theorem unit_paired (A : ClassicalGroup) :
    QuotientDual.Paired (⇑(unitRep A)) (⇑(unitRep A)) (LinearMap.mul ℂ ℂ) where
  continuous := continuous_fst.mul continuous_snd
  left x h := by simpa using h 1
  right y h := by simpa using h 1
  adjoint _ _ _ := rfl

/-- The genuine central-character condition in the ordinary cases. -/
theorem unit_genuine (A : ClassicalGroup) (hA : A.sig.kind ≠ .M) :
    Genuine A.native.defining (unitRep A) :=
  fun hm ↦ (hA hm).elim

/-- At the exponent of the constant coefficient the strict margin of
Definition 6.9 is exactly the inequality in Example 6.10. -/
theorem unit_margin (S A : Signature) :
    0 < first S A (unitOrder A) ↔ 2 * A.kind.nu A.dim < (S.dim : ℝ) := by
  unfold first unitOrder
  constructor <;> intro h <;> linarith

/-- Example 6.10 for the actual spherical profile and paired scalar lines.
The HC lower bound used by `unit_bounded` also holds in rank zero. -/
theorem example_6_10 (A : ClassicalGroup) (hA : A.sig.kind ≠ .M)
    {N : ℝ} (hN : 2 * A.sig.kind.nu A.sig.dim < N) :
    Genuine A.native.defining (unitRep A) ∧
    QuotientDual.Paired (⇑(unitRep A)) (⇑(unitRep A)) (LinearMap.mul ℂ ℂ) ∧
    Convergent A.native.geometry A.sig.kind.mult (A.sig.kind.nu A.sig.dim)
      N A.native.profile (unitRep A) (LinearMap.mul ℂ ℂ) := by
  refine ⟨unit_genuine A hA, unit_paired A, unitOrder A.sig, ?_, unit_bounded A⟩
  unfold unitOrder
  linarith

/-- For these inputs, (6.7) and the projection of corrected Proposition
6.12 use one and the same integral form and the fixed exponent −ν'. -/
theorem unit_integral {S A : ClassicalGroup} {l : ℕ}
    {B : Oscillator (S.G × A.G) l}
    (P : DualPair S.native.defining A.native.defining B)
    (h : A.sig.kind = S.sig.kind.dual)
    (hN : 2 * A.sig.kind.nu A.sig.dim < (S.sig.dim : ℝ)) :
    ∃ p q c, ∃ I : MatrixIntegral A.dg (coefficients (unitRep A) (LinearMap.mul ℂ ℂ))
        (fun g ↦ B.coeff (1,g)) p q c,
      0 < c ∧ Projects B I (unitRep A) ∧
      QuotientDual.Paired ((Symplectic.target B).onQuotient I)
        ((Symplectic.target B).onRight I) (Pairing.reduce I.form) ∧
      Bounded S.native.geometry S.sig.kind.mult
        (Symplectic.corrected S.sig A.sig (unitOrder A.sig)) S.native.profile
        ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form) :=
  ClassicalGroup.proposition_6_12 P h (unit_continuous A) (unit_bounded A)
    ((unit_margin S.sig A.sig).mpr hN)

end BMSZ.Analysis.Sharp
