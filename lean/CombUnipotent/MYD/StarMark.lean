import CombUnipotent.MYD.StarMarkLabels
import CombUnipotent.MYD.StarMarkRegular

/-! # The quaternionic operators on the painting chains of (11.2) -/

namespace BMSZ.Orbit.MYD.Theta
open BMSZ.Analysis SYD _root_.ILS
variable {s : Kind} {E : ILS} {xs : DualPart}

/-- The exact first descent in the painting recursion, allowing zero padding. -/
theorem starTheta_diagram (hq : quaternionic s) (hp : Partition (orthogonal s) xs)
    (ht : Typed s E) (hs : HasShape E.unmark xs) :
    starTheta s xs (sig E.unmark) 0 (generator E.tail) = generator E := by
  have hu := (Quaternionic.situation hp hq ht.signed hs).1
  rw [← show ILS.unmark E.tail = E.unmark.tail by cases E <;> rfl] at hu
  have ht' : Typed s.dual E.tail := by
    cases E with
    | nil => trivial
    | cons _ _ => exact ht.2
  have hh := starTheta_good hq hu ht' ((sig_total _).trans (hs.size hp.sorted)) ht.signed.signature
  rw [(star_delta hq hu).1,Nat.sub_self] at hh
  exact hh.trans (starLift_tail hq ht rfl)

end BMSZ.Orbit.MYD.Theta

namespace Quaternionic
open BMSZ.Orbit BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta
open BMSZ.Orbit.SYD (cols sig unmark_sig)
variable {n m : ℕ} {a b : Fin n → ℕ}

/-- Equation (9.31) at every nonempty C* stage of (11.2). -/
theorem linearC_paper {a b : Fin (n + 1) → ℕ} (hs : Separated a b) (τ : CStar a b) :
    linearC hs τ = starTheta .Cstar (cols τ.diagram.unmark) τ.sign 0
      (linearD hs.rest hs.left (descentC hs τ)) := by
  rw [linearC_eq,foldC_eq,linearD_eq,foldD_eq]
  have h := τ.diagram_sign hs
  rw [unmark_sig,Prod.mk.injEq] at h
  have hz : sig τ.diagram.unmark = τ.sign :=
    Prod.ext (Int.ofNat_inj.mp h.1) (Int.ofNat_inj.mp h.2)
  have hh := starTheta_diagram (s := .Cstar) rfl τ.diagram_typed.signed.partition
    τ.diagram_typed (fun _ ↦ rfl)
  rw [hz,show τ.diagram.tail = (descentC hs τ).diagram by
    rw [augment_CStar hs,ILS.augment,List.tail_cons]] at hh
  exact hh.symm

/-- Equation (9.32), including the terminal D* step of (11.2). -/
theorem linearD_paper (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i) (τ : DStar m a b) :
    linearD hs hl τ = starTheta .Dstar (cols τ.diagram.unmark) τ.signature 0
      (linearC hs (descentD hs hl τ)) := by
  rw [linearD_eq,foldD_eq,linearC_eq,foldC_eq]
  have h := τ.diagram_sign hs hl
  rw [unmark_sig,Prod.mk.injEq] at h
  have hz : sig τ.diagram.unmark = τ.signature :=
    Prod.ext (Int.ofNat_inj.mp h.1) (Int.ofNat_inj.mp h.2)
  have hh := starTheta_diagram (s := .Dstar) rfl τ.diagram_typed.signed.partition
    τ.diagram_typed (fun _ ↦ rfl)
  rw [hz,show τ.diagram.tail = (descentD hs hl τ).diagram by
    rw [augment_DStar hs hl,ILS.augment,List.tail_cons]] at hh
  exact hh.symm

end Quaternionic
