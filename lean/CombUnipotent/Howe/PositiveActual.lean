import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.AlgebraicHowe
import CombUnipotent.AC.RealizedLength
import CombUnipotent.AC.ExactProjection
import CombUnipotent.Howe.PositiveHowe
import CombUnipotent.Howe.PositiveMultiplicity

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

/-- A positive nonzero projection from any realization of the classical algebraic lift is simple. -/
theorem simple_positive_projection [Nontrivial Y]
    (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hm : M.Irreducible) (hr : Z.Realizes M T)
    (N : HC t Y) (p : HC.Projection T N)
    (C : Analysis.Positive.Form Y) (he : ∀ x y, conj (C y x) = C x y)
    (hc : ∀ x, x ≠ 0 → 0 < (C x x).re)
    (hk : ∀ k : t.realCompact, ∀ x y, C (N.K k.val x) (N.K k.val y) = C x y)
    (hl : ∀ a : real P, ∀ x y, C (N.D (realInclusion P a) x) y + C x (N.D (realInclusion P a) y) = 0) :
    N.Irreducible := by
  have hT : T.FiniteLength := Z.finite_on_realization hs ht M hm.length T hr
  have hf : FiniteTypes N.K := finite_quotient ht hT p.onto p.respects
  exact Z.irreducible_positive_quotient (Z.algebraic_howe hs ht) hs.sheets ht.sheets hm hr N p.p p.onto p.respects hf C he hc hk hl

end BMSZ.AC.Model
