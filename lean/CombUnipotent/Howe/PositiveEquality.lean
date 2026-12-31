import CombUnipotent.Howe.PositiveActual
import CombUnipotent.AC.DetectionIdentify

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
open Orbit Orbit.Levi Homogeneous BMSZ.Theory.Annihilator Counting.Continuation
attribute [local instance 2000] LieRing.ofAssociativeRing

/-- A nonzero positive quotient identifies the algebraic Howe lift at equal ranks. -/
theorem simple_positive_lift_of_rank [Nontrivial Y]
    (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hm : M.Irreducible) (hr : Z.Realizes M T)
    (N : HC t Y) (p : HC.Projection T N)
    (C : Analysis.Positive.Form Y) (he : ∀ x y, conj (C y x) = C x y)
    (hc : ∀ x, x ≠ 0 → 0 < (C x x).re)
    (hk : ∀ k : t.realCompact, ∀ x y, C (N.K k.val x) (N.K k.val y) = C x y)
    (hl : ∀ a : real P, ∀ x y, C (N.D (realInclusion P a) x) y + C x (N.D (realInclusion P a) y) = 0)
    {xs : DualPart} (hx : (shape P xs).Nonempty)
    (F : HC.Filtration T) (U : HC.Filtration N) (hb : T.bounded xs)
    (eq : complexRank (orbitBundles (dualCover t) xs) (U.targetCycle ht xs) =
      complexRank (orbitBundles (dualCover t) xs) (F.targetCycle ht xs))
    (hd : Nontrivial ↥p.p.ker →
      AV.DualSpace.dim (tracePoint P '' shape P xs) ≤
        AV.DualSpace.dim ((AV.enveloping (matrixLie P)).av (HC.sub p.respects.ker).fibre)) :
    N.Irreducible ∧ T.Irreducible ∧ ∃ e : Z.Full M ≃ₗ[ℂ] Y, e.toLinearMap = p.p ∧
      HC.Respects T N e.toLinearMap ∧ HC.Respects N T e.symm.toLinearMap := by
  have hn := Z.simple_positive_projection hs ht hm hr N p C he hc hk hl
  obtain ⟨hT, e, heq, h₁, h₂⟩ := p.simple_of_equal_ranks ht hx F U hb eq hd hn
  exact ⟨hn, hT, e, heq, h₁, h₂⟩

end BMSZ.AC.Model
