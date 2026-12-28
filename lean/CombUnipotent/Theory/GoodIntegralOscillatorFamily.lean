import CombUnipotent.Theory.GoodIntegralOscillatorRaw
import CombUnipotent.Theory.GoodIntegralOscillatorActual

/-! # From raw simultaneous oscillator diagrams to the full family in Section 10 -/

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

attribute [local instance] ClassicalGroup.locally

open Analysis.RootDensity Analysis.ActualMargins
open Orbit.MYD _root_.ILS _root_.ACResult

namespace SignatureData

variable {S A : Stage} (P : Program S A)

/-- Before proving simplicity. The index `k` specifies the signature
and the twist, but all entries have the same block embeddings. -/
structure Raw (P : Program S A) where
  B : Block P
  read : ∀ k : Source P, Entry P B (atTest P k)

def raw (hs : S.toClassicalGroup.CoverData) (ha : A.toClassicalGroup.CoverData)
    (hd : A.sig.kind = S.sig.kind.dual) : Raw P :=
  let B := Classical.choice (blocks P ha hd)
  ⟨B,sample P B hs hd⟩

namespace Raw

variable {P} (z : Raw P) (h : Rallis.ClassicalInput)

include z in
theorem dual (k : Source P) : A.sig.kind = S.sig.kind.dual :=
  (z.read k).d.src.trans (congrArg Kind.dual (test_kind P k))

include z in
theorem appears (k : Source P) :
    Two.Appears (atTest P k).sig A.sig (small P).sig P.orbit.sum
      (kappa S.sig.kind P.orbit.sum (A.signs.1+A.signs.2)) :=
  Or.inl ⟨test_split P (z.dual k) k,test_dim P k⟩

/-- The model used at one member of this family. -/
def problem (k : Source P) : Rallis.Problem :=
  let ph := phases (z.read k).standard
  ⟨_,_,ph.middle,ph.large,Rallis.scope (z.read k).d (z.appears k) (test_size P k)⟩

theorem on_member (k : Source P) (e : (z.problem k).Model) :
    Rallis.Conclusion (z.read k).d.ambient :=
  Rallis.of_model _ (z.appears k) (phases (z.read k).standard) (z.problem k).appears e

include h in
theorem actual (k : Source P) : Rallis.Conclusion (z.read k).d.ambient :=
  Rallis.actual _ (z.appears k) (phases (z.read k).standard) h (test_size P k)

include h in
theorem kernel (k : Source P) :
    (SiegelVacuum.average (z.read k).d (z.appears k)).ker =
      relations (Symplectic.source (z.read k).d.ambient) :=
  Rallis.actual_kernel _ _ (phases (z.read k).standard) h (test_size P k)

def on_family (e : ∀ k, (z.problem k).Model) :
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
  simple k := (z.on_member k (e k)).simple

def diagrams : FamilyBounds.Weak.Diagrams A.toClassicalGroup (small P) (large S)
    S.sig.kind P.orbit A.signs (picked P) :=
  z.on_family fun k ↦ Rallis.all_models.mp h (z.problem k)

end Raw
end SignatureData
end OscillatorChoice

end BMSZ.Theory.GoodIntegral
