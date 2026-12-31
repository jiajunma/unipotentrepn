import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.AlgebraicHowe
import CombUnipotent.AC.RealizedLength
import CombUnipotent.Howe.PositiveColumns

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

/-- Simplicity for a positive image of the normalized polynomial lift. -/
theorem simple_normalized_image [Nontrivial Y]
    (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (hm : M.Irreducible)
    (N : HC t Y) (p : Z.Full M →ₗ[ℂ] Y) (hp : Function.Surjective p)
    (hK : ∀ g x, p (Z.K M g x) = N.K g (p x))
    (hD : ∀ a x, p (Z.D M a x) = N.D a (p x))
    (C : Analysis.Positive.Form Y) (he : ∀ x y, conj (C y x) = C x y)
    (hc : ∀ x, x ≠ 0 → 0 < (C x x).re)
    (hk : ∀ k : t.realCompact, ∀ x y, C (N.K k.val x) (N.K k.val y) = C x y)
    (hl : ∀ a : real P, ∀ x y, C (N.D (realInclusion P a) x) y + C x (N.D (realInclusion P a) y) = 0) :
    N.Irreducible := by
  exact Z.irreducible_image_of_columns
    (Z.columns_of_harmonics hs ht (Z.algebraic_harmonics hs ht))
    Z.algebraic_length hs ht hv hm N p hp hK hD C he hc hk hl

end BMSZ.AC.Model
