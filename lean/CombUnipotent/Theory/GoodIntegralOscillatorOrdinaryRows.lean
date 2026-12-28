import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryTest
import CombUnipotent.Theory.GoodIntegralOscillatorFamily

/-! # Constructing the simultaneous upper diagrams from ordinary Howe theory -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis (Kind Model)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.Heisenberg Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open Module

namespace OscillatorChoice

open Analysis.Symplectic.Two Analysis.QuotientDual
open ClassicalGroup
attribute [local instance] locally model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Analysis.RootDensity Analysis.ActualMargins
open Orbit.MYD _root_.ILS _root_.ACResult

namespace SignatureData.Raw

variable {S A : Stage} {P : Program S A} (z : Raw P)

theorem actual_finite (k : Source P) (h : (z.problem k).Ordinary) :
    Rallis.FiniteHowe (z.read k).d.ambient :=
  h _ _ (z.read k).d.D₀ ((phases (z.read k).standard).ambient.normalized _ _
    (z.problem k).appears.matching)

theorem actual_simple (k : Source P) (h : (z.problem k).Ordinary) :
    Positive.Irreducible (Symplectic.trivialFull (z.read k).d.ambient) :=
  Rallis.Orbital.haar_simple (z.appears k) (phases (z.read k).standard)
    (Rallis.Split.actual (z.problem k).appears) (z.actual_finite k h)

theorem actual_average (k : Source P) (h : (z.problem k).Ordinary) :
    (SiegelVacuum.average (z.read k).d (z.appears k)).ker =
      relations (Symplectic.source (z.read k).d.ambient) :=
  Rallis.Orbital.exact_kernel (z.appears k) (phases (z.read k).standard)
    (Rallis.Split.actual (z.problem k).appears)
    (InductionStep.admissible (Rallis.complete _) (Rallis.inverse_compact _)
      (z.actual_finite k h).multiplicity)

def ordinary (h : ∀ k, (z.problem k).Ordinary) :
    FamilyBounds.Weak.Diagrams A.toClassicalGroup (small P) (large S)
      S.sig.kind P.orbit A.signs (picked P) where
  source := rfl
  final := by rw [small,signature]; rfl
  S := atTest P
  kind := test_kind P
  signs := test_signs P
  l k := (z.read k).l
  m k := (z.read k).m
  n k := (z.read k).n
  d k := (z.read k).d
  phase k := phases (z.read k).standard
  left k := (z.read k).left.trans (z.read _).left.symm
  right k := (z.read k).right.trans (z.read _).right.symm
  cont := by rw [(z.read _).right]; exact z.B.cont_ι
  simple k := z.actual_simple k (h k)

theorem same (h : ∀ k, (z.problem k).Ordinary) (e : ∀ k, (z.problem k).Model) :
    z.ordinary h = z.on_family e := rfl

end SignatureData.Raw
end OscillatorChoice

end BMSZ.Theory.GoodIntegral
