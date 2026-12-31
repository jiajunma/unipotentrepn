import CombUnipotent.Howe.PositiveRadicalMap
import CombUnipotent.Howe.PositiveActual
import CombUnipotent.Howe.RadicalNonvanishing
import CombUnipotent.Howe.RadicalHermitian
import CombUnipotent.Howe.RadicalCompact
import CombUnipotent.Howe.RadicalLie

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

/-- The nonzero radical quotient of a nonnegative form on the actual lift is simple. -/
theorem simple_radical_image
    (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hm : M.Irreducible) (hr : Z.Realizes M T)
    (B : Analysis.Positive.Form (Z.Full M)) (h : ∀ x, Nonnegative (B x x))
    (hk : ∀ k : t.realCompact, ∀ x y, B (T.K k.val x) (T.K k.val y) = B x y)
    (hl : ∀ a : real P, ∀ x y, B (T.D (realInclusion P a) x) y + B x (T.D (realInclusion P a) y) = 0)
    (hne : B ≠ 0) (hi : T.Invariant B.ker) : (HC.quotient hi).Irreducible := by
  letI : Nontrivial (Z.Full M ⧸ B.ker) := (nonzero_iff_quotient h).mp hne
  exact Z.simple_positive_projection hs ht hm hr (HC.quotient hi) (radicalMap B hi)
    (Analysis.Positive.descended h) (descended_hermitian h)
    (Analysis.Positive.descended_pos h) (descended_compact hi h hk)
    (descended_lie hi h hl)

end BMSZ.AC.Model
