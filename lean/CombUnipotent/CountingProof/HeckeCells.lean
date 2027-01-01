import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.Cartans.RealParameterDoubleSpan
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The two regular bases of Counting H11

Use the bilinear dot product on complex functions. The two factors of the
group act by precomposition. The convention for the right factor agrees
with the action on basis indices by inverse right multiplication.
-/

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The sign of the Coxeter length, now in the complex numbers. -/
def complexSign (z : W) : ℂ := (-1) ^ cs.length z

/-- The canonical column specialized at one and extended to the complex numbers. -/
def complexColumn (y x : W) : ℂ := (atOneColumn cs y x : ℂ)

/-- Complex entries of the signed inverse transpose. -/
def complexDual (b y x : W) : ℂ := (dualColumn cs b y x : ℂ)

/-- The bilinear dot product in the standard group basis. -/
def columnDot {I : Type} [Fintype I] (f g : I → ℂ) : ℂ := ∑ i : I, f i * g i

/-- Left multiplication and inverse right multiplication on the basis indices. -/
def regularOperator (p : W × W) : Module.End ℂ (W → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun x : W => p.1⁻¹ * x * p.2)

/-- Conjugate the left factor by the longest element, leaving the right one fixed. -/
def changeLeft (b : W) (p : W × W) : W × W := (b * p.1 * b, p.2)

end BMSZ.Counting.Hecke
