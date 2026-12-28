import CombUnipotent.Theory.GoodIntegralOscillatorBlocks
import CombUnipotent.Theory.GoodIntegralOscillatorPhases

/-! # A family of raw diagrams with no irreducibility or additional compact data -/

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

abbrev Source (P : Program S A) := Cases S.sig.kind P.orbit
abbrev Block (P : Program S A) :=
  ClassicalGroup.Block.System A.toClassicalGroup (small P) (large S)

theorem test_kind (k : Source P) : (atTest P k).sig.kind = S.sig.kind := by
  rw [atTest,intermediate_sig]
  rfl

theorem test_signs (k : Source P) :
    ((atTest P k).sig.p,(atTest P k).sig.q) = k.val.1 := by
  rw [atTest,intermediate_sig]
  rfl

theorem test_dim (k : Source P) : (atTest P k).sig.dim = P.orbit.sum := by
  rw [atTest,intermediate_sig,middle_dim,P.dim]

theorem test_split (hd : A.sig.kind = S.sig.kind.dual) (k : Source P) :
    Split (atTest P k).sig A.sig (small P).sig
      (kappa S.sig.kind P.orbit.sum (A.signs.1 + A.signs.2)) := by
  obtain ⟨hp,hr,_⟩ := test_data P.setup.part P.setup.star_even P.member k.prop
  rw [atTest,intermediate_sig,small,signature]
  refine ⟨by rw [middle_dim,P.dim]; exact P.setup.size,hd,rfl,rfl,rfl,?_⟩
  exact (P.setup.split hp hr).ambient

/-- The three normalized oscillators at one intermediate group.
The fixed diagram of spaces supplies the block embeddings. -/
structure Entry (B : Block P) (T : ClassicalGroup) where
  l : ℕ
  m : ℕ
  n : ℕ
  d : ClassicalGroup.Diagram T A.toClassicalGroup (small P) (large S) l m n
  left : d.j = B.j
  right : d.ι = B.ι
  space : d.space = B.space
  standard : ClassicalGroup.Block.StandardDiagram d

variable (B : Block P)

theorem entry_exists (T : ClassicalGroup) (hT : T.CoverData)
    (hd : A.sig.kind = S.sig.kind.dual) (ht : T.sig.kind = S.sig.kind) :
    Nonempty (Entry P B T) := by
  have ha : A.sig.kind = T.sig.kind.dual := by rw [ht,hd]
  have hu : (small P).sig.kind = T.sig.kind.dual := by rw [small,signature,ht]; rfl
  obtain ⟨l,m,n,d,hj,hi,he,hs⟩ := B.standard hT ha hu
  exact ⟨⟨l,m,n,d,hj,hi,he,hs⟩⟩

def sample (hS : S.toClassicalGroup.CoverData) (hd : A.sig.kind = S.sig.kind.dual)
    (k : Source P) : Entry P B (atTest P k) :=
  Classical.choice (entry_exists P B _ (intermediate_cover hS _) hd (test_kind P k))

end SignatureData
end OscillatorChoice

end BMSZ.Theory.GoodIntegral
