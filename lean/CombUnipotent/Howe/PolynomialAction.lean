import CombUnipotent.Howe.PolynomialStatements
import CombUnipotent.Howe.PolynomialRealization

/-!
# Realization and uniqueness for the algebraic oscillator action

All maps below are identified by their actual operators. In
particular, uniqueness on the quotient is equality of Harish-Chandra
structures on its prescribed underlying vector space.
-/

noncomputable section
namespace BMSZ.AC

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

open OrbitFibre.Regular

theorem vacuum_directions (s : Cover G Q) (t : Cover H P) : VacuumDirections s t := by
  intro ht h A
  obtain ⟨c,hc,hv⟩ := ht.vacuum_curve h A
  exact ⟨c,hc.origin,hv.derivative.continuousAt,curve_entry hc,hv.derivative⟩

namespace Model
variable (Z : Model s t α β b)

theorem polynomial_lie : Z.PolynomialLie := by
  refine ⟨Z.targetLie,Z.targetLie_apply,fun A B ↦ ?_⟩
  simp only [targetLie_apply,omega_bracket]

def polynomialCompact : H →* Module.End ℂ (Pol ι) where
  toFun := Z.polynomialOp
  map_one' := LinearMap.ext Z.move_one
  map_mul' g h := LinearMap.ext (Z.move_mul g h)

theorem polynomial_rational (ht : ClassicalCover t) : Rational t Z.polynomialCompact := by
  intro p
  obtain ⟨f,hf,h⟩ := Z.move_polynomial p
  obtain ⟨u,hu⟩ := ht.square
  have hs : Scalar (fun z ↦ MvPolynomial.eval z u) := ⟨u,fun _ ↦ rfl⟩
  refine ⟨_,_,Expression.smul hs hf,Expression.constant 0,fun k ↦ ?_⟩
  change t.vacuum k • b.move k p =
    ev (t.rep k).toLinearMap u • f (Infinitesimal.point (t.rep k).toLinearMap) + t.vacuum k • 0
  rw [h,hu,smul_smul,pow_two,smul_zero,add_zero]

theorem polynomial_compact : Z.PolynomialCompact :=
  fun ht ↦ ⟨Z.polynomialCompact,fun _ _ ↦ rfl,Z.polynomial_rational ht,Z.omega_covariant⟩

theorem polynomial_differential : Z.PolynomialDifferential := by
  intro ht h A
  obtain ⟨c,hc,hv⟩ := ht.vacuum_curve h A
  exact ⟨c,hc.origin,hv.derivative.continuousAt,curve_entry hc,Z.move_derivative hc hv⟩

theorem realization_unique {M : HC s X} {T U : HC t (Z.Full M)}
    (h : Z.Realizes M T) (k : Z.Realizes M U) : T = U := by
  have hk : T.K = U.K := MonoidHom.ext fun g ↦ (h.1 g).trans (k.1 g).symm
  have hd : T.D = U.D := LinearMap.ext fun A ↦ (h.2 A).trans (k.2 A).symm
  cases T
  cases U
  cases hk
  cases hd
  rfl

theorem realization : Z.Realization := by
  intro ht h X _ _ M
  exact ⟨Z.fullHC M ht h,Z.realizes_full M ht h,
    fun _ he ↦ Z.realization_unique he (Z.realizes_full M ht h)⟩

end Model
end BMSZ.AC
