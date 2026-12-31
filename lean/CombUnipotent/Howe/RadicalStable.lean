import CombUnipotent.Howe.PositiveRadicalMap
import CombUnipotent.AC.OrbitBoundCoreEquation
import CombUnipotent.AC.OrbitBoundCoreBound
import CombUnipotent.Howe.RadicalStrict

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
open Orbit Orbit.Levi Homogeneous BMSZ.Theory BMSZ.Theory.Annihilator Counting.Continuation
attribute [local instance 2000] LieRing.ofAssociativeRing
open Analysis.Positive

/-- The stable-core bounds recover the full lift and its original strict form. -/
theorem strict_simple_of_core [Nontrivial (Z.Full M)]
    (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hm : M.Irreducible) (hr : Z.Realizes M T)
    (B : Analysis.Positive.Form (Z.Full M)) (h : ∀ x, Nonnegative (B x x))
    (hk : ∀ k : t.realCompact, ∀ x y, B (T.K k.val x) (T.K k.val y) = B x y)
    (hl : ∀ a : real P, ∀ x y, B (T.D (realInclusion P a) x) y + B x (T.D (realInclusion P a) y) = 0)
    {xs : DualPart} (hx : (shape P xs).Nonempty)
    (F : HC.Filtration T) (U : HC.Filtration (HC.quotient (invariant_radical ht.sheets h hk hl)))
    (eq : complexRank (orbitBundles (dualCover t) xs) (U.targetCycle ht xs) =
      complexRank (orbitBundles (dualCover t) xs) (F.targetCycle ht xs))
    {ω : Type} {D : Central.Extension (UniversalEnvelopingAlgebra ℂ (matrixLie P)) ω}
    {χ : TypeAPacket.Character (UniversalEnvelopingAlgebra ℂ (matrixLie P))}
    (u : TypeAPacket.Duflo (UniversalEnvelopingAlgebra ℂ (matrixLie P)))
    (hcore : D.core u χ ≤ T.fibre.ann)
    (hlo : AV.DualSpace.dim (tracePoint P '' shape P xs) ≤
      AV.DualSpace.dim ((AV.enveloping (matrixLie P)).variety (D.core u χ)))
    (hu : (AV.enveloping (matrixLie P)).variety (D.core u χ) ⊆ tracePoint P '' shapeClosure P xs) :
    T.Irreducible ∧ B ≠ 0 ∧ (∀ x, x ≠ 0 → 0 < (B x x).re) ∧
      (HC.quotient (invariant_radical ht.sheets h hk hl)).Irreducible ∧
      ∃ e : Z.Full M ≃ₗ[ℂ] ((Z.Full M) ⧸ B.ker), e.toLinearMap = B.ker.mkQ ∧
        HC.Respects T (HC.quotient (invariant_radical ht.sheets h hk hl)) e.toLinearMap ∧
        HC.Respects (HC.quotient (invariant_radical ht.sheets h hk hl)) T e.symm.toLinearMap := by
  exact Z.strict_simple_of_equal_ranks hs ht hm hr B h hk hl hx F U eq u
    (RankBound.equations_of_core u hcore) hlo
    (RankBound.bounded_of_core u hcore hu)

end BMSZ.AC.Model
