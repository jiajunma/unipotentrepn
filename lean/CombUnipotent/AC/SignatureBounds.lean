import CombUnipotent.AC.NativeBounds

/-! # The two bounds on every admissible dual signature pair -/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer Cycle.Stabilizer.SquareRoot
open scoped TensorProduct

open Orbit Orbit.Levi OrbitFibre Bundles
open Cycle Cayley.KS
open scoped Fibres
open Homogeneous hiding Poly
open LocalAssumptions

/-- Both estimates with arbitrary filtrations and all four kernel
terms, on the given signatures, without a target orbit assumption
on simple modules. -/
theorem symbol_bounds_signatures (s a : Analysis.RootDensity.Signature)
    (hd : a.kind = s.kind.dual) :
    Native.Comparisons (ClassicalGroup.standardPair s a hd)
      (fun _ _ _ N xs ↦ ∀ U : HC.Filtration N, U.Supported xs) :=
  Native.symbols _

/-- JAMS Lemma 8.5 for the algebraic lift and Theorem 8.17. The only
additional input is the target simple module assertion of Lemma 8.2. -/
theorem theorem_8_17_signatures (s a : Analysis.RootDensity.Signature)
    (hd : a.kind = s.kind.dual)
    [DenseOrbit (ClassicalLift.target (ClassicalGroup.standardGroup s)
      (ClassicalGroup.standardGroup a))] :
    Native.Comparisons (ClassicalGroup.standardPair s a hd)
      (fun _ _ _ N xs ↦ N.bounded xs) :=
  Native.annihilator _

end BMSZ.AC
