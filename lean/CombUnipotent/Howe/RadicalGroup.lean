import CombUnipotent.Howe.PositiveRadicalMap
import CombUnipotent.Theory.JAMSGroupDuflo
import CombUnipotent.AC.OrbitBoundN5Core
import CombUnipotent.Howe.RadicalCore

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

open Analysis.SectionTen.InductionStep
variable {S : ClassicalGroup}
variable {V X G H ι : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H S.space}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly S.V) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

variable (Z : Model s t α β b) {M : HC s X} {T : HC t (Z.Full M)}
open PositiveQuotient Analysis.Polar.Lie Analysis.RootDensity Analysis.SectionTen.HarishChandra
open scoped ComplexConjugate
open Orbit Orbit.Levi Homogeneous BMSZ.Theory BMSZ.Theory.Annihilator Counting.Continuation
attribute [local instance 2000] LieRing.ofAssociativeRing

/-- The positive lifting criterion on the original defining space of the classical target. -/
theorem simple_positive_lift_on_group [Nontrivial Y]
    (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hm : M.Irreducible) (hr : Z.Realizes M T)
    (N : HC t Y) (p : HC.Projection T N)
    (C : Analysis.Positive.Form Y) (he : ∀ x y, conj (C y x) = C x y)
    (hc : ∀ x, x ≠ 0 → 0 < (C x x).re)
    (hk : ∀ k : t.realCompact, ∀ x y, C (N.K k.val x) (N.K k.val y) = C x y)
    (hl : ∀ a : real S.space, ∀ x y, C (N.D (realInclusion S.space a) x) y + C x (N.D (realInclusion S.space a) y) = 0)
    {xs : DualPart} (hx : (shape S.space xs).Nonempty)
    (F : HC.Filtration T) (U : HC.Filtration N)
    (eq : complexRank (orbitBundles (dualCover t) xs) (U.targetCycle ht xs) =
      complexRank (orbitBundles (dualCover t) xs) (F.targetCycle ht xs))
    {ω : Type} {D : Central.Extension (UniversalEnvelopingAlgebra ℂ (matrixLie S.space)) ω}
    {χ : TypeAPacket.Character (UniversalEnvelopingAlgebra ℂ (matrixLie S.space))}
    (hi : D.core (Theory.Paper.JAMS.Family.group_duflo S AlgEquiv.refl) χ ≤ T.fibre.ann)
    (hlo : AV.DualSpace.dim (tracePoint S.space '' shape S.space xs) ≤
      AV.DualSpace.dim ((AV.enveloping (matrixLie S.space)).variety (D.core (Theory.Paper.JAMS.Family.group_duflo S AlgEquiv.refl) χ)))
    (hu : (AV.enveloping (matrixLie S.space)).variety (D.core (Theory.Paper.JAMS.Family.group_duflo S AlgEquiv.refl) χ) ⊆ tracePoint S.space '' shapeClosure S.space xs) :
    N.Irreducible ∧ T.Irreducible ∧ ∃ e : Z.Full M ≃ₗ[ℂ] Y, e.toLinearMap = p.p ∧
      HC.Respects T N e.toLinearMap ∧ HC.Respects N T e.symm.toLinearMap := by
  exact Z.simple_positive_lift_of_core hs ht hm hr N p C he hc hk hl hx F U eq
    (Theory.Paper.JAMS.Family.group_duflo S AlgEquiv.refl) hi hlo hu

end BMSZ.AC.Model
