import CombUnipotent.Theory.GoodIntegralOscillatorSignature

/-! # One pair of block embeddings for the prescribed row and every test signature -/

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

def canonical (s : Signature) : ClassicalGroup := (ClassicalGroup.standard_exists s).choose

theorem signature (s : Signature) : (canonical s).sig = s :=
  (ClassicalGroup.standard_exists s).choose_spec.1

theorem cover (s : Signature) : (canonical s).CoverData :=
  (ClassicalGroup.standard_exists s).choose_spec.2.1

def intermediate (S : Stage) (s : Signature) : ClassicalGroup :=
  if s = S.sig then S.toClassicalGroup else canonical s

theorem intermediate_sig (S : Stage) (s : Signature) :
    (intermediate S s).sig = s := by
  unfold intermediate
  split
  · exact (by assumption : s = S.sig).symm
  exact signature _

theorem intermediate_cover (h : S.toClassicalGroup.CoverData) (s : Signature) :
    (intermediate S s).CoverData := by
  unfold intermediate
  split
  · exact h
  exact cover _

abbrev small := canonical (last P)
abbrev large (S : Stage) := canonical (doubled S.sig)
abbrev atTest (k : Cases S.sig.kind P.orbit) := intermediate S (middle P k)

theorem selected_eq : atTest P (picked P) = S.toClassicalGroup := by
  rw [atTest,middle_selected,intermediate,ite_eq_left rfl]

theorem blocks (h : A.toClassicalGroup.CoverData) (hd : A.sig.kind = S.sig.kind.dual) :
    Nonempty (ClassicalGroup.Block.System A.toClassicalGroup (small P) (large S)) := by
  apply ClassicalGroup.Block.System.nonempty h (cover _) (cover _)
  rw [signature,signature]
  exact ambient P hd

theorem test_size (k : Cases S.sig.kind P.orbit) :
    2 ≤ (atTest P k).sig.dim := by
  rw [atTest,intermediate_sig,middle_dim,P.dim]
  exact P.setup.size

theorem test_ambient (k : Cases S.sig.kind P.orbit) :
    (large S).sig = doubled (atTest P k).sig := by
  rw [large,signature,atTest,intermediate_sig,doubled_middle]

end SignatureData
end OscillatorChoice

end BMSZ.Theory.GoodIntegral
