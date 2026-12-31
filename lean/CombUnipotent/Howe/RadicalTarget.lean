import CombUnipotent.Howe.PositiveRadicalMap
import CombUnipotent.Theory.JAMSGroupDuflo
import CombUnipotent.Howe.RadicalStable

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
open Analysis.Positive

/-- Strict positivity and simplicity on the classical target from stable-core estimates. -/
theorem strict_simple_of_core_on_group [Nontrivial (Z.Full M)]
    (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hm : M.Irreducible) (hr : Z.Realizes M T)
    (B : Analysis.Positive.Form (Z.Full M)) (h : ∀ x, Nonnegative (B x x))
    (hk : ∀ k : t.realCompact, ∀ x y, B (T.K k.val x) (T.K k.val y) = B x y)
    (hl : ∀ a : real S.space, ∀ x y, B (T.D (realInclusion S.space a) x) y + B x (T.D (realInclusion S.space a) y) = 0)
    {xs : DualPart} (hx : (shape S.space xs).Nonempty)
    (F : HC.Filtration T) (U : HC.Filtration (HC.quotient (invariant_radical ht.sheets h hk hl)))
    (eq : complexRank (orbitBundles (dualCover t) xs) (U.targetCycle ht xs) =
      complexRank (orbitBundles (dualCover t) xs) (F.targetCycle ht xs))
    {ω : Type} {D : Central.Extension (UniversalEnvelopingAlgebra ℂ (matrixLie S.space)) ω}
    {χ : TypeAPacket.Character (UniversalEnvelopingAlgebra ℂ (matrixLie S.space))}
    (hcore : D.core (Theory.Paper.JAMS.Family.group_duflo S AlgEquiv.refl) χ ≤ T.fibre.ann)
    (hlo : AV.DualSpace.dim (tracePoint S.space '' shape S.space xs) ≤
      AV.DualSpace.dim ((AV.enveloping (matrixLie S.space)).variety (D.core (Theory.Paper.JAMS.Family.group_duflo S AlgEquiv.refl) χ)))
    (hu : (AV.enveloping (matrixLie S.space)).variety (D.core (Theory.Paper.JAMS.Family.group_duflo S AlgEquiv.refl) χ) ⊆ tracePoint S.space '' shapeClosure S.space xs) :
    T.Irreducible ∧ B ≠ 0 ∧ (∀ x, x ≠ 0 → 0 < (B x x).re) ∧
      (HC.quotient (invariant_radical ht.sheets h hk hl)).Irreducible ∧
      ∃ e : Z.Full M ≃ₗ[ℂ] ((Z.Full M) ⧸ B.ker), e.toLinearMap = B.ker.mkQ ∧
        HC.Respects T (HC.quotient (invariant_radical ht.sheets h hk hl)) e.toLinearMap ∧
        HC.Respects (HC.quotient (invariant_radical ht.sheets h hk hl)) T e.symm.toLinearMap := by
  exact Z.strict_simple_of_core hs ht hm hr B h hk hl hx F U eq (Theory.Paper.JAMS.Family.group_duflo S AlgEquiv.refl) hcore hlo hu

end BMSZ.AC.Model
