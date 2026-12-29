import CombUnipotent.Howe.BalancedModules
import CombUnipotent.Howe.OppositeModel
import CombUnipotent.Howe.PolynomialAction

/-!
# The source action on the polynomials

Reverse the model and restore the opposite Lie algebra, before
passing to any tensor product. In particular the source action has
the differential and sheet conditions required for compact balance.
-/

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


variable (Z : Model s t α β b)
  (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)

def targetHC (ht : ClassicalCover t)
    (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature) :
    HC t (Pol ι) where
  K := Z.polynomialCompact
  D := Z.targetLie
  lie A B := by simp only [targetLie_apply,omega_bracket]
  cov k A p := by simp only [targetLie_apply]; exact Z.omega_covariant k A p
  reg := Z.polynomial_rational ht
  diff A := by simp only [targetLie_apply]; exact Z.polynomial_differential ht hv A

def sourceHC (hs : ClassicalCover s)
    (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature) :
    HC s (Pol ι) :=
  let U := Z.exchanged
  let h := exchange_vacuum Z.chart.dual hv
  letI := (pullback (Complex.I • β) (Complex.I • α)).toAlgebra
  letI := (pullback (Complex.I • α) (Complex.I • β)).toAlgebra
  (U.targetHC hs.opposite h).restore

theorem sourceHC_compact (hs : ClassicalCover s) (g : G) (p : Pol ι) :
    (Z.sourceHC hs hv).K g p = a g p := rfl

theorem sourceHC_lie (hs : ClassicalCover s) (A : Q.g) : (Z.sourceHC hs hv).D A = Z.omega A :=
  let U := Z.exchanged
  let h := Z.exchanged_omegaLeft A
  letI := (pullback (Complex.I • β) (Complex.I • α)).toAlgebra
  letI := (pullback (Complex.I • α) (Complex.I • β)).toAlgebra
  (U.targetLie_apply (reverseLie Q A)).trans h

include hv in
theorem balance_omega (hs : ClassicalCover s) (M : HC s X) (f : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y)
    (hk : ∀ g p x, f (a g p) (M.K g x) = f p x)
    (hd : ∀ u p x, f (Z.omega (HC.direction Q u) p) x + f p (M.D (HC.direction Q u) x) = 0)
    (A : Q.g) (p : Pol ι) (x : X) :
    f (Z.omega A p) x + f p (M.D A x) = 0 := by
  rw [← Z.sourceHC_lie hv hs A]
  apply (Z.sourceHC hs hv).balance_directions M hs f hk _ A p x
  intro u q y
  rw [Z.sourceHC_lie]
  exact hd u q y

end BMSZ.AC.Model
