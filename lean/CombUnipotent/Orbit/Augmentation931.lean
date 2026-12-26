import CombUnipotent.Orbit.WeakLift
import CombUnipotent.Orbit.SignedRecognition

/-! # The defect needed in Construction (9.31) and its behavior under good descent -/

noncomputable section

namespace BMSZ.Orbit.SYD.Augmentation
open BMSZ.Analysis (Kind)

variable {s : Kind} {E F : SYD} {z a : Signs} {d k : ℕ}

/-- In (9.31), k is the amount removed from each coordinate and d
is the amount added to each coordinate in the augmentation parameter.
Test both inequalities before subtracting natural numbers. -/
def run (s : Kind) (z : Signs) (k d : ℕ) (E : SYD) : Option SYD := by
  letI (v : Signs) : Decidable (RowOK s v) := by unfold RowOK; split <;> infer_instance
  exact if eqPair k ≤ hd E ∧ base E ≤ z + eqPair d ∧
      RowOK s (z + eqPair d - base E) then
    some ((z + eqPair d - base E) :: remove E (eqPair k))
  else none

theorem run_iff :
    run s z k d E = some F ↔
      eqPair k ≤ hd E ∧ ∃ a, RowOK s a ∧ a + base E = z + eqPair d ∧
        F = a :: remove E (eqPair k) := by
  unfold run
  split
  · next h =>
    obtain ⟨hc,hle,ha⟩ := h
    constructor
    · intro he
      exact ⟨hc,_,ha,Prod.ext (Nat.sub_add_cancel hle.1) (Nat.sub_add_cancel hle.2),
        (Option.some.inj he).symm⟩
    · rintro ⟨_,a,_,he,rfl⟩
      rw [← he,add_comm a,SYD.add_sub]
  · next h =>
    simp only [reduceCtorEq,false_iff]
    rintro ⟨hc,a,ha,he,_⟩
    apply h
    rw [← he,add_comm a,SYD.add_sub]
    exact ⟨hc,SYD.le_add _ _,ha⟩

theorem cut_base (hc : eqPair k ≤ hd E) :
    base (remove E (eqPair k)) + eqPair (2*k) = base E := by
  have hs := remove_sig hc
  obtain ⟨h₁,h₂⟩ := hc
  have hf : fc (remove E (eqPair k)) + eqPair k = fc E := by
    have he : fc E = ((hd E).1 + (fc E.tail).2,(hd E).2 + (fc E.tail).1) := by
      cases E <;> rfl
    rw [he]
    ext <;> simp [remove,fc,eqPair] <;> simp [eqPair] at h₁ h₂ <;> omega
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,base,eqPair] at hf hs ⊢
  omega

theorem balance (h : run s z k d E = some F) :
    sig F + eqPair (2*k) = z + eqPair d := by
  obtain ⟨hc,a,_,he,rfl⟩ := run_iff.mp h
  rw [sig_cons,add_assoc,cut_base hc,he]

theorem target_iff (h : run s z k d E = some F) : sig F = z ↔ d = 2*k := by
  have he := balance h
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,eqPair] at he ⊢
  omega

theorem printed (h : run s z k k E = some F) : sig F + eqPair k = z := by
  have he := balance h
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,eqPair] at he ⊢
  omega

theorem good {xs : DualPart} {n : ℕ} (hs : oddFree s) (hg : Good s xs n)
    (hk : n = xs.tail.sum + 2*k) (z : Signs) :
    run s z k k = run s z k (2*k) := by
  have he := hg.naive (by cases s <;> simp_all [oddFree,orthogonal,quaternionic])
  rw [show k = 0 by omega, Nat.mul_zero]

end BMSZ.Orbit.SYD.Augmentation
