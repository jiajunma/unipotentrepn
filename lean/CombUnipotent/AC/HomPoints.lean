import CombUnipotent.AC.HomModel
import CombUnipotent.Analysis.IntegralFockWeyl

/-! # The two point matrices and principal polynomials of the unitary Hom polarization -/

noncomputable section

namespace BMSZ.AC.TypeA.HomSymbol

open Matrix Module
open scoped Classical
open MvPolynomial Howe.JointTest
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Fock

variable {ι : Type} {N n : ℕ}

/-- Polynomial creating part of a single ordered product z_i d_j. -/
def quadraticSite (σ : ι → Bool) (i j : ι) : Pol ι :=
  (if σ i then X i else 0) * (if σ j then 0 else X j)

variable (s : Fin N → Bool) (t : Fin n → Bool)

abbrev Sites (N n : ℕ) := Fin N × Fin n
abbrev AxisSpace (n : ℕ) := Fin n → ℂ

/-- The unequal-sign variables form the matrix from the small to the large space. -/
def pointA : (Sites N n → ℂ) →ₗ[ℂ] Matrix (Fin N) (Fin n) ℂ :=
  (Matrix.ofLinearEquiv ℂ).toLinearMap.comp (LinearMap.pi fun i ↦ LinearMap.pi fun a ↦
    if sameSign s t (i,a) then 0 else LinearMap.proj (i,a))

/-- The equal-sign variables form the matrix from the large to the small space. -/
def pointB : (Sites N n → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin N) ℂ :=
  (Matrix.ofLinearEquiv ℂ).toLinearMap.comp (LinearMap.pi fun a ↦ LinearMap.pi fun i ↦
    if sameSign s t (i,a) then LinearMap.proj (i,a) else 0)

def toLarge : (Sites N n → ℂ) →ₗ[ℂ] (AxisSpace n →ₗ[ℂ] AxisSpace N) :=
  Matrix.toLin'.toLinearMap.comp (pointA s t)

def toSmall : (Sites N n → ℂ) →ₗ[ℂ] (AxisSpace N →ₗ[ℂ] AxisSpace n) :=
  Matrix.toLin'.toLinearMap.comp (pointB s t)

/-- Trace against E_ij reads the ji entry. -/
def readEntry (i j : Fin n) : Coordinate (AxisSpace n) :=
  (LinearMap.proj j).comp (LinearMap.applyₗ (R := ℂ) (Pi.single i (1 : ℂ)))

def targetEntry (i j : Fin N) : Pol (Sites N n) :=
  ∑ a, quadraticSite (sameSign s t) (i,a) (j,a)

/-- This is the creation polynomial on the input after imposing the diagonal relation. -/
def sourceEntry (a c : Fin n) : Pol (Sites N n) :=
  ∑ i, quadraticSite (sameSign s t) (i,c) (i,a)

abbrev targetAlgebra : Algebra (Poly (AxisSpace N)) (Pol (Sites N n)) :=
  (pullback (toSmall s t) (toLarge s t)).toAlgebra

abbrev sourceAlgebra : Algebra (Poly (AxisSpace n)) (Pol (Sites N n)) :=
  (pullback (toLarge s t) (toSmall s t)).toAlgebra

end BMSZ.AC.TypeA.HomSymbol
