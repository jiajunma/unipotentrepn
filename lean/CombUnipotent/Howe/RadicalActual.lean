import CombUnipotent.Howe.PositiveRadicalMap
import CombUnipotent.Howe.RadicalImage
import CombUnipotent.Howe.RadicalInvariant
import CombUnipotent.Howe.RadicalNonvanishing

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

variable (Z : Model s t α β b) {M : HC s X} {T : HC t (Z.Full M)}
open PositiveQuotient Analysis.Polar.Lie Analysis.RootDensity Analysis.SectionTen.HarishChandra
open scoped ComplexConjugate
open Analysis.Positive

/-- The canonical radical image is nonzero and simple exactly when the invariant form is nonzero. -/
theorem radical_simple_iff
    (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hm : M.Irreducible) (hr : Z.Realizes M T)
    (B : Analysis.Positive.Form (Z.Full M)) (h : ∀ x, Nonnegative (B x x))
    (hk : ∀ k : t.realCompact, ∀ x y, B (T.K k.val x) (T.K k.val y) = B x y)
    (hl : ∀ a : real P, ∀ x y, B (T.D (realInclusion P a) x) y + B x (T.D (realInclusion P a) y) = 0) :
    B ≠ 0 ↔ (HC.quotient (invariant_radical ht.sheets h hk hl)).Irreducible := by
  constructor
  · intro hne
    exact Z.simple_radical_image hs ht hm hr B h hk hl hne
      (invariant_radical ht.sheets h hk hl)
  · intro hirr
    exact (nonzero_iff_quotient h).mpr hirr.1

end BMSZ.AC.Model
