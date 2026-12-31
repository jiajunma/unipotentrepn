import CombUnipotent.Theory.GoodIntegralActualLie

/-! # The normalized degenerate series at every nonterminal flag -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M)

/-- The doubled comparison is only used in defining dimension at least two. -/
structure Index (L : Stages) where
  {xs : DualPart}
  {x : ℕ}
  p : Paint (x :: xs)
  hd : 2 ≤ (L.obj p).sig.dim

structure Flag {L : Stages} (i : Index L) where
  a : OscillatorChoice.Input L i.p i.hd
  k : Cases (L.obj i.p).sig.kind (i.p.program (L.labels i.p) (L.labels i.p.tail) i.hd).orbit
  u : a.Z.family.Coordinates k

abbrev Choices (L : Stages) := ∀ i : Index L, Flag i

namespace Flag
variable {L : Stages} {i : Index L} (f : Flag i)

theorem positive : 0 < f.a.R.sig.dim := by
  let z := i.p.program (L.labels i.p) (L.labels i.p.tail) i.hd
  exact SiegelCharacter.ambient_positive z.setup z.member f.a.Z.family (picked z)

def normalized : f.a.Z.family.SiegelFactors :=
  Directional.factors f.u f.positive (SiegelSeed.seed f.u)

def problem : ClassicalGroup.Family.SiegelProblem where
  A := (L.obj i.p.tail).toClassicalGroup
  U := f.a.U
  R := f.a.R
  s := (L.obj i.p).sig.kind
  xs := (i.p.program (L.labels i.p) (L.labels i.p.tail) i.hd).orbit
  q := (L.obj i.p.tail).signs
  family := f.a.Z.family
  setup := (i.p.program (L.labels i.p) (L.labels i.p.tail) i.hd).setup
  supported := ⟨_,(i.p.program (L.labels i.p) (L.labels i.p.tail) i.hd).member⟩
  twist _ := rfl
  factors := f.normalized

/-- The native decomposition on the normalized factors of each individual flag. -/
theorem native_rallis :
  f.problem.Rallis := by
  exact (ClassicalGroup.RallisRange.decomposition f.problem).1

theorem rallis_strict (hc : f.problem.s = .Cstar) :
    ClassicalGroup.RallisRange.Strict f.problem
      (OscillatorChoice.Rallis.LowerFamily.Z f.problem hc) :=
  (ClassicalGroup.RallisRange.decomposition f.problem).2 hc

end Flag

end BMSZ.Theory.GoodIntegral.Actual
