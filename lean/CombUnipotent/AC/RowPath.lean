import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring

/-! # The polynomial family on a single graded Jordan row

The input multiplicities may vanish. Taking the coefficient ring to be a
polynomial ring gives the relative row, while taking it to be a field gives a
fibre. The two factors at opposite eigenvalues receive the same multiplicity.
-/

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial

variable {R ι : Type} [CommRing R]

/-- A primary factor with its full multiplicity. -/
def primary (c : R) (n : ℕ) : R[X] :=
  (X - C c) ^ n

/-- The two primary factors of an opposite pair. -/
def opposite (c : R) (n : ℕ) : R[X] :=
  primary c n * primary (-c) n

/-- The noncentral blocks in one row of the parabolic family. -/
def wings (u : Finset ι) (α : ι → R) (b : ι → ℕ) (s : R) : R[X] :=
  ∏ i ∈ u, opposite (s * α i) (b i)

/-- The equation defining the row, including its zero primary. -/
def equation (u : Finset ι) (α : ι → R) (b : ι → ℕ) (a : ℕ) (s : R) : R[X] :=
  X ^ a * wings u α b s

/-- The two quotient maps together, without a coprimality assumption. -/
def splitRow (p q : R[X]) :
    AdjoinRoot (p * q) →ₐ[R] AdjoinRoot p × AdjoinRoot q :=
  (AdjoinRoot.algHomOfDvd R (p * q) p (dvd_mul_right p q)).prod
    (AdjoinRoot.algHomOfDvd R (p * q) q (dvd_mul_left q p))

/-- The substitution sending the generator of the source to minus the
generator of the target, whenever it annihilates the defining equation. -/
def reflectRow (p q : R[X]) (h : aeval (-AdjoinRoot.root q) p = 0) :
    AdjoinRoot p →ₐ[R] AdjoinRoot q :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId R (AdjoinRoot q)) (-AdjoinRoot.root q) h

end BMSZ.AC.TypeA.Row
