import CombUnipotent.Howe.PositiveRadicalMap
import CombUnipotent.AC.OrbitBoundEqualNonzero
import CombUnipotent.AC.OrbitBoundN5
import CombUnipotent.Howe.RadicalActual
import CombUnipotent.Howe.RadicalInjective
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
open Orbit Orbit.Levi Homogeneous BMSZ.Theory BMSZ.Theory.Annihilator Counting.Continuation
attribute [local instance 2000] LieRing.ofAssociativeRing
open Analysis.Positive

/-- The equal-rank radical quotient recovers strict positivity and simplicity of the full lift. -/
theorem strict_simple_of_equal_ranks [Nontrivial (Z.Full M)]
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
    (he : D.Equations χ T.fibre.ann)
    (hlo : AV.DualSpace.dim (tracePoint P '' shape P xs) ≤
      AV.DualSpace.dim ((AV.enveloping (matrixLie P)).variety (D.core u χ)))
    (hb : T.bounded xs) :
    T.Irreducible ∧ B ≠ 0 ∧ (∀ x, x ≠ 0 → 0 < (B x x).re) ∧
      (HC.quotient (invariant_radical ht.sheets h hk hl)).Irreducible ∧
      ∃ e : Z.Full M ≃ₗ[ℂ] ((Z.Full M) ⧸ B.ker), e.toLinearMap = B.ker.mkQ ∧
        HC.Respects T (HC.quotient (invariant_radical ht.sheets h hk hl)) e.toLinearMap ∧
        HC.Respects (HC.quotient (invariant_radical ht.sheets h hk hl)) T e.symm.toLinearMap := by
  let hi := invariant_radical ht.sheets h hk hl
  let p := radicalMap B hi
  haveI hqt : Nontrivial (Z.Full M ⧸ B.ker) :=
    RankBound.nontrivial_of_equal_ranks u p ht hx F U he hlo hb eq
  have hB : B ≠ 0 := (nonzero_iff_quotient h).mpr hqt
  have hqi : (HC.quotient hi).Irreducible :=
    (Z.radical_simple_iff hs ht hm hr B h hk hl).mp hB
  rcases RankBound.simple_of_character u p ht hx F U he hlo hb eq hqi with
    ⟨hT, e, heq, hres1, hres2⟩
  have hin : Function.Injective p.p := by
    rw [← heq]
    exact e.injective
  have hstrict : ∀ x, x ≠ 0 → 0 < (B x x).re :=
    strict_of_radical_injective hi h hin
  refine ⟨hT, hB, hstrict, hqi, e, ?_, hres1, hres2⟩
  change e.toLinearMap = p.p
  exact heq

end BMSZ.AC.Model
