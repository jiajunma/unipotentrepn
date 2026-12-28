import CombUnipotent.Theory.GoodIntegralOscillatorRows
import CombUnipotent.Analysis.IntegralFockBlockDiagram

/-! # Ambient and test group signatures determined by the painted program -/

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

def ambientType (s : Kind) := if s = .M then Kind.D else s.dual

/-- Formula (7.20), with the even orthogonal type for the sum of two
odd orthogonal defining spaces. -/
def doubled (s : Signature) : Signature :=
  ⟨ambientType s.kind,half s,half s,by
    have h := s.valid
    cases e : s.kind <;>
      simp [ambientType,half,Valid,e,Kind.dual,Signature.dim] at h ⊢ <;> omega⟩

def last : Signature :=
  let t := finalSig S.sig.kind P.orbit A.signs
  ⟨S.sig.kind.dual,t.1,t.2,P.setup.last_valid (p := S.signs) P.dim S.row⟩

def middle (k : Cases S.sig.kind P.orbit) : Signature :=
  ⟨S.sig.kind,k.val.1.1,k.val.1.2,by
    obtain ⟨hp,hr,_⟩ := test_data P.setup.part P.setup.star_even P.member k.prop
    exact (valid_iff (p := k.val.1)).mpr ⟨hr,by rw [hp]; exact P.setup.parity⟩⟩

theorem middle_dim (k : Cases S.sig.kind P.orbit) :
    (middle P k).dim = S.sig.dim :=
  (test_data P.setup.part P.setup.star_even P.member k.prop).1.trans P.dim.symm

theorem middle_selected : middle P (picked P) = S.sig := by
  change Signature.mk S.sig.kind S.sig.p S.sig.q _ = _
  rfl

theorem same_signature (k l : Cases S.sig.kind P.orbit) (e : k.val.1 = l.val.1) :
    middle P k = middle P l := by
  have hp := congrArg Prod.fst e
  have hq := congrArg Prod.snd e
  simp only [middle,hp,hq]

theorem doubled_middle (k : Cases S.sig.kind P.orbit) :
    doubled (middle P k) = doubled S.sig := by
  have h : half (middle P k) = half S.sig := by
    unfold half
    rw [middle_dim,show (middle P k).kind = S.sig.kind by rfl]
  simp only [doubled,h,show (middle P k).kind = S.sig.kind by rfl]

theorem ambient (hd : A.sig.kind = S.sig.kind.dual) :
    ActualExtension.Ambient A.sig (last P) (doubled S.sig) := by
  have h : A.sig.dim + kappa S.sig.kind P.orbit.sum (A.signs.1+A.signs.2) = half S.sig :=
    (P.setup.split (p := S.signs) P.dim S.row).ambient
  constructor
  · change half _ = A.sig.q + (A.sig.p + _)
    rw [← h,Signature.dim]
    dsimp only [SYD.eqPair]
    omega
  · change half _ = A.sig.p + (A.sig.q + _)
    rw [← h,Signature.dim]
    dsimp only [SYD.eqPair]
    omega
  · simp only [ActualExtension.orth,doubled,last,ambientType,hd]
    cases S.sig.kind <;> simp [Kind.dual]

end SignatureData
end OscillatorChoice

end BMSZ.Theory.GoodIntegral
