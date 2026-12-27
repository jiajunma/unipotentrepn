import CombUnipotent.Unitary.Opposition

/-! # When a prescribed list of power signatures comes from a signed diagram -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD

namespace Profile

variable {E F : SYD} {p : ℕ → Signs}

theorem signature_cons (a : Signs) (E : SYD) :
    sig (a::E) = a + (eqPair (rows E) + sig E.tail) := by
  cases E with
  | nil => simp [sig,fc,eqPair,rows]
  | cons b E =>
    rw [sig_pair]
    simp only [rows,List.tail_cons,eqPair,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
    omega

def SameSize (E : SYD) (p : ℕ → Signs) : Prop :=
  ∀ i, (p i).1 + (p i).2 = (powers E i).1 + (powers E i).2

/-- At each step, the two required multiplicities must be nonnegative. -/
def Admissible (E : SYD) (p : ℕ → Signs) : Prop :=
  ∀ i, eqPair (rows (E.drop (i+1))) + p (i+2) ≤ p i

def read : SYD → (ℕ → Signs) → SYD
  | [],_ => []
  | _::E,p => (p 0 - (eqPair (rows E) + p 2)) :: read E (fun j ↦ p (j+1))

theorem of_powers (E : SYD) : Admissible E (powers E) := by
  intro i
  induction i generalizing E with
  | zero =>
    cases E with
    | nil => simp [powers,rows,eqPair,sig]
    | cons a E =>
      rw [powers_zero,signature_cons,powers_succ _ 1,powers_succ _ 0,powers_zero]
      change eqPair (rows E) + sig E.tail ≤ a + (eqPair (rows E) + sig E.tail)
      exact ⟨Nat.le_add_left _ _,Nat.le_add_left _ _⟩
  | succ i ih =>
    rw [powers_succ E (i+2),powers_succ E i]
    simpa only [List.drop_tail] using ih E.tail

theorem SameSize.tail {a : Signs} (hs : SameSize (a::E) p) : SameSize E (fun i ↦ p (i+1)) :=
  fun i ↦ by simpa only [powers_succ,List.tail_cons] using hs (i+1)

theorem Admissible.tail {a : Signs} (ha : Admissible (a::E) p) :
    Admissible E (fun i ↦ p (i+1)) :=
  fun i ↦ by simpa only [List.drop_succ_cons] using ha (i+1)

theorem read_spec (hs : SameSize E p) (ha : Admissible E p) :
    cols (read E p) = E.cols ∧ powers (read E p) = p := by
  induction E generalizing p with
  | nil =>
    refine ⟨rfl,funext fun i ↦ ?_⟩
    have := hs i
    simp [read,powers,sig,Prod.ext_iff] at *
    omega
  | cons a E ih =>
    obtain ⟨hc,hp⟩ := ih hs.tail ha.tail
    let G := read E (fun j ↦ p (j+1))
    have hr : rows G = rows E := by rw [← first_cols,show G.cols = _ from hc,first_cols]
    have ht : sig G.tail = p 2 := by
      have hv : powers G (0+1) = p 2 := congrFun hp 1
      rwa [powers_succ,powers_zero] at hv
    have hb : eqPair (rows E) + p 2 ≤ p 0 := ha 0
    have hx : sig (read (a::E) p) = p 0 := by
      rw [read,signature_cons,hr,ht]
      exact Prod.ext (Nat.sub_add_cancel hb.1) (Nat.sub_add_cancel hb.2)
    have he : powers (read (a::E) p) = p := by
      funext i
      cases i with
      | zero => exact hx
      | succ i =>
        rw [powers_succ,read,List.tail_cons]
        exact congrFun hp i
    refine ⟨?_,he⟩
    have ht₀ := hs 0
    have ht₁ := hs 1
    have hm := powers_total (read (a::E) p) 0
    have hn := powers_total (read (a::E) p) 1
    rw [he] at hm hn
    rw [powers_total] at ht₀ ht₁
    rw [read,cols,cols,hc]
    simp only [ranks,read,cols,List.drop_zero,List.sum_cons,List.drop_succ_cons,hc] at *
    exact congrArg (fun i ↦ i :: cols E) (by omega)

theorem of_match (hc : F.cols = E.cols) (hp : powers F = p) :
    SameSize E p ∧ Admissible E p := by
  subst p
  constructor
  · intro i
    rw [powers_total,powers_total,hc]
  · intro i
    have he : rows (E.drop (i+1)) = rows (F.drop (i+1)) := by
      rw [← first_cols,← first_cols (List.drop _ F),drop_columns,drop_columns,hc]
    rw [he]
    exact of_powers F i

theorem recognition :
    (∃! F : SYD, F.cols = E.cols ∧ powers F = p) ↔ SameSize E p ∧ Admissible E p := by
  constructor
  · rintro ⟨F,⟨hc,hp⟩,_⟩
    exact of_match hc hp
  · rintro ⟨hs,ha⟩
    obtain ⟨hc,hp⟩ := read_spec hs ha
    refine ⟨read E p,⟨hc,hp⟩,fun G ⟨hc',hp'⟩ ↦ ?_⟩
    exact powers_ext (hc'.trans hc.symm) (fun j ↦ congrFun (hp'.trans hp.symm) j)

end Profile

end BMSZ.TypeA.Induction
