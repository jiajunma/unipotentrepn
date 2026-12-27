import CombUnipotent.Unitary.InverseProfile

/-! # A four-step sign pattern for repeated ordinary tensor lifts -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD

namespace Profile

variable {E F : SYD} {p : ℕ → Signs}

/-- The large group moment is the output. In the Hom convention the
small group moment is the input. In the printed coinvariant convention
the small group moment is the opposite of the input. -/
def source (contra : Bool) (F : SYD) : SYD :=
  if contra then F.tail else oppose F.tail

def observed (contra : Bool) : ℕ → SYD → Signs
  | 0,F => sig F
  | i+1,F => observed contra i (source contra F)

/-- Convert between the signature read at depth i and the inertia
of the power i at the top of the tower. -/
def adjust (contra : Bool) (i : ℕ) (z : Signs) : Signs :=
  if contra ∨ i%4 < 2 then z else z.swap

theorem adjust_twice (c : Bool) (i : ℕ) (z : Signs) : adjust c i (adjust c i z) = z := by
  unfold adjust
  split <;> rfl

theorem adjust_step (c : Bool) (i : ℕ) (F : SYD) :
    adjust c i (powers (source c F) i) = adjust c (i+1) (powers F (i+1)) := by
  cases c
  · rw [source,ite_eq_right (by decide),powers_succ,oppose_powers]
    simp only [adjust,Bool.false_eq_true,false_or]
    split_ifs <;> first | rfl | omega
  · simp [adjust,source,powers_succ]

theorem observed_eq (c : Bool) (i : ℕ) (F : SYD) :
    observed c i F = adjust c i (powers F i) := by
  induction i generalizing F with
  | zero => simp [observed,adjust]
  | succ i ih => rw [observed,ih,adjust_step]

def Tracks (c : Bool) (E F : SYD) : Prop :=
  F.cols = E.cols ∧ ∀ i, observed c i F = powers E i

def target (c : Bool) (E : SYD) (i : ℕ) : Signs := adjust c i (powers E i)

variable {c : Bool}
theorem tracks_iff :
    Tracks c E F ↔ F.cols = E.cols ∧ powers F = target c E := by
  simp only [Tracks,observed_eq]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ funext fun i ↦ ?_,fun he i ↦ ?_⟩
  · rw [target,← h i,adjust_twice]
  · rw [he,target,adjust_twice]

theorem target_size (c : Bool) (E : SYD) : SameSize E (target c E) := by
  intro i
  unfold target adjust
  split <;> simp [Nat.add_comm]

theorem exists_tracks :
    (∃! F, Tracks c E F) ↔ Admissible E (target c E) := by
  simp_rw [tracks_iff]
  rw [recognition,and_iff_right (target_size _ _)]

theorem corrected_iff : Tracks true E F ↔ F = E := by
  rw [tracks_iff]
  constructor
  · rintro ⟨hc,hp⟩
    exact powers_ext hc (fun i ↦ by simp [hp,target,adjust])
  · rintro rfl
    exact ⟨rfl,funext fun i ↦ by simp [target,adjust]⟩

theorem Tracks.symm (h : Tracks c E F) : Tracks c F E := by
  rw [tracks_iff] at h ⊢
  exact ⟨h.1.symm,funext fun i ↦ by rw [target,h.2,target,adjust_twice]⟩

theorem Tracks.unique {G : SYD} (h : Tracks c E F) (k : Tracks c E G) : F = G := by
  rw [tracks_iff] at h k
  exact powers_ext (h.1.trans k.1.symm) fun i ↦ congrFun (h.2.trans k.2.symm) i

theorem Tracks.signature (h : Tracks c E F) : sig F = sig E := h.2 0

theorem Tracks.down (h : Tracks c E F) : Tracks c E.tail (source c F) := by
  refine ⟨?_,fun i ↦ ?_⟩
  · unfold source
    split <;> simp [← tail_cols,h.1]
  · rw [← powers_succ,← h.2,observed]

theorem tracks_step (hc : F.cols = E.cols) (hs : sig F = sig E)
    (ht : Tracks c E.tail (source c F)) : Tracks c E F := by
  refine ⟨hc,fun i ↦ ?_⟩
  cases i with
  | zero => exact hs
  | succ i => rw [observed,ht.2,powers_succ]

theorem tracks_decoded (h : Admissible E (target c E)) : Tracks c E (read E (target c E)) :=
  tracks_iff.mpr (read_spec (target_size _ _) h)

end Profile

end BMSZ.TypeA.Induction
