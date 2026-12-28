import CombUnipotent.Theory.GoodIntegralOscillatorRemiddle
import CombUnipotent.Theory.SiegelResidualSigns

/-! # The even signatures of the lower family with the same two outer embeddings -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}
open RootDensity ActualMargins
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open ClassicalGroup.Family

namespace LowerFamily

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  (F : ClassicalGroup.Family A U R s xs q) (i : Cases s xs) (hc : s = .Cstar)

def sig (r : Lower xs) : Signature :=
  ⟨.Cstar,r.val.1,r.val.2,((lower_signatures (xs := xs) _).mp r.prop).2⟩

def group (r : Lower xs) := SignatureData.canonical (sig r)

theorem kind (r : Lower xs) : (group r).sig.kind = .Cstar := by
  rw [group,SignatureData.signature]
  rfl

theorem size (hn : 2 ≤ xs.sum) (r : Lower xs) :
    (group r).sig.dim + 2 = xs.sum := by
  rw [group,SignatureData.signature,Signature.dim]
  exact (congrArg (· + 2) ((lower_signatures (xs := xs) _).mp r.prop).1).trans
    (Nat.sub_add_cancel hn)

theorem signs (r : Lower xs) : ((group r).sig.p,(group r).sig.q) = r.val := by
  rw [group,SignatureData.signature]
  rfl

theorem reversed (r : Lower xs) :
    ((group (SiegelResidual.reverse r)).sig.p,(group (SiegelResidual.reverse r)).sig.q) =
      ((group r).sig.q,(group r).sig.p) := by
  rw [signs]
  exact (congrArg Prod.swap (signs r)).symm

theorem different (r t : Lower xs) (hne : r ≠ t) : group r ≠ group t := by
  intro he
  exact hne (Subtype.ext ((signs r).symm.trans (he.symm ▸ signs t)))

def entry (r : Lower xs) : Entry (F.d i) (group r) :=
  Classical.choice (replace (F.d i) (F.phase i) (group r) (SignatureData.cover _)
    ((kind r).trans ((F.kind i).trans hc).symm))

def residue (hc : s = .Cstar) (hn : 2 ≤ xs.sum) : F.Residue (Lower xs) where
  H := group
  l r := (entry F i hc r).l
  m r := (entry F i hc r).m
  n r := (entry F i hc r).n
  d r := (entry F i hc r).row
  phase r := (entry F i hc r).phases
  kind := kind
  size := size hn
  left r := (entry F i hc r).left.trans (F.left i)
  right r := (entry F i hc r).right.trans (F.right i)

theorem match_signs (hn : 2 ≤ xs.sum) :
    SiegelResidual.SignsMatch (residue F i hc hn) := signs

theorem same_space (hn : 2 ≤ xs.sum) (r : Lower xs) :
    ((residue F i hc hn).d r).space = (F.d i).space := (entry F i hc r).space

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
