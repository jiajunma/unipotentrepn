import CombUnipotent.AC.NativeEquality
import CombUnipotent.Orbit.Doubling

/-! # Definition 10.1 on all normalized signature pairs -/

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

variable {S A : ClassicalGroup} (P : ClassicalGroup.SchrödingerPair S A)

variable {xs : DualPart}

/-- The equality on the actual algebraic lift needs only the source
annihilator bound, even for an empty orbit fibre on the polarized slice. -/
theorem Native.good_symbol_equality (h : Orbit.Good S.sig.kind xs (finrank ℂ A.V))
    (hx : (shape S.space xs).Nonempty) :
    Native.Equality P xs (fun _ _ _ T ↦ ∀ U : HC.Filtration T, U.Supported xs) :=
  Native.symbol_equality P h.1 h.extra hx

theorem good_equality_signatures (s a : Analysis.RootDensity.Signature)
    (hd : a.kind = s.kind.dual)
    (h : Orbit.Good s.kind xs (finrank ℂ (ClassicalGroup.standardGroup a).V))
    (hx : (shape (ClassicalGroup.standardGroup s).space xs).Nonempty) :
    Native.Equality (ClassicalGroup.standardPair s a hd) xs
      (fun _ _ _ T ↦ ∀ U : HC.Filtration T, U.Supported xs) :=
  Native.symbol_equality _ h.1 h.extra hx

/-- The extra conclusion here is the target annihilator bound. -/
theorem good_bounded_signatures (s a : Analysis.RootDensity.Signature)
    (hd : a.kind = s.kind.dual)
    [DenseOrbit (ClassicalLift.target (ClassicalGroup.standardGroup s)
      (ClassicalGroup.standardGroup a))]
    (h : Orbit.Good s.kind xs (finrank ℂ (ClassicalGroup.standardGroup a).V))
    (hx : (shape (ClassicalGroup.standardGroup s).space xs).Nonempty) :
    Native.Equality (ClassicalGroup.standardPair s a hd) xs (fun _ _ _ T ↦ T.bounded xs) :=
  Native.bounded_equality _ h.1 h.extra hx

end BMSZ.AC
