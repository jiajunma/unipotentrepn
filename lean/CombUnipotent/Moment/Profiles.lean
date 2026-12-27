import CombUnipotent.Moment.GradePower

/-! # Signed multiplicities and the signatures of the successive power images -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Signed
open ClassicalSpace SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

variable {e : Module.End ℂ V}

def ranks (e : Module.End ℂ V) (n : ℕ) : Signs :=
  (finrank ℂ (part C e n 1),finrank ℂ (part C e n (-1)))

def ends (e : Module.End ℂ V) (n : ℕ) : Signs :=
  (finrank ℂ (C.kernelEnd e n 1),finrank ℂ (C.kernelEnd e n (-1)))

def pair (e : Module.End ℂ V) (n : ℕ) : Signs :=
  (finrank ℂ (C.kernelEndPiece e n 1),finrank ℂ (C.kernelEndPiece e n (-1)))

/-- The two multiplicities of length n+1 are measured at the kernel ends. -/
structure Reads (e : Module.End ℂ V) (E : SYD) : Prop where
  nilpotent : IsNilpotent e
  rows (n : ℕ) : pair C e n = E.value n

theorem ranks_zero (e : Module.End ℂ V) : ranks C e 0 = C.gradingSignature := by
  have ht : range (e^0) = ⊤ := by rw [pow_zero]; exact range_id
  unfold ranks part gradingSignature
  rw [ht,inf_top_eq,inf_top_eq]

theorem ranks_one (e : Module.End ℂ V) :
    ranks C e 1 = (Mode.gradeRank C e 1,Mode.gradeRank C e (-1)) := by
  unfold ranks part
  rw [pow_one]
  rfl

theorem ranks_vanish {m n : ℕ} (h : e^m = 0) (hm : m ≤ n) : ranks C e n = 0 := by
  unfold ranks part
  rw [pow_eq_zero_of_le hm h,range_zero,inf_bot_eq,inf_bot_eq,finrank_bot]
  rfl

theorem diagram_step (E : SYD) :
    E.sig + (sig E.tail.tail).swap = E.hd + (sig E.tail) + (sig E.tail).swap := by
  match E with
  | [] => rfl
  | [a] => simp [sig,fc]
  | a :: b :: E =>
    have h := fc_total E
    rw [sig_pair]
    apply Prod.ext <;> simp only [List.tail_cons,hd_cons,Prod.fst_add,Prod.snd_add,
      Prod.fst_swap,Prod.snd_swap,sig] <;> omega

theorem drop_step (E : SYD) (n : ℕ) :
    (sig (E.drop n)) + (sig (E.drop (n+2))).swap =
      E.value n + (sig (E.drop (n+1))) + (sig (E.drop (n+1))).swap := by
  have hh : hd (E.drop n) = E.value n := by simp [hd,value,List.getD]
  simpa only [List.tail_drop,hh] using diagram_step (E.drop n)

variable [FiniteDimensional ℂ V]

theorem ranks_step (he : e ∈ C.p) (n : ℕ) :
    ranks C e n = ends C e n + (ranks C e (n+1)).swap := by
  refine Prod.ext (rank_step C he n (one_mul _)) ?_
  have hh := rank_step C he n (a := -1) (by simp)
  rw [neg_neg] at hh
  exact hh

theorem ends_step (e : Module.End ℂ V) (n : ℕ) :
    ends C e n = pair C e n + ends C e (n+1) :=
  Prod.ext (C.kernelEndPiece_add_finrank e n 1).symm
    (C.kernelEndPiece_add_finrank e n (-1)).symm

theorem profile_step (he : e ∈ C.p) (n : ℕ) :
    ranks C e n + (ranks C e (n+2)).swap =
      pair C e n + ranks C e (n+1) + (ranks C e (n+1)).swap := by
  rw [ranks_step C he n,ends_step C e n,add_right_comm,
    add_assoc (pair C e n),← ranks_step C he (n+1)]

end Signed

end BMSZ.Moment
