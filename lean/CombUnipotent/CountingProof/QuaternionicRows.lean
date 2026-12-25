import CombUnipotent.CountingProof.QuaternionicInput
import CombUnipotent.Orbit.LiftTerms

/-!
# Inverting the quaternionic signed rows on an arbitrary dual partition

Signed row functions are compared modulo all terminal zero entries.
The input to the inverse is an arbitrary typed signed diagram of the
specified BV shape.
-/

namespace Quaternionic
open BMSZ.Orbit (SYD Signs RowOK bothEven)
open BMSZ.Orbit.SYD

variable {n : ℕ} {a b : Fin n → ℕ} {m x y : ℕ} {xs : DualPart} {E : SYD}

/-- A shape test can be split at a single column even for the empty list. -/
theorem shape_step :
    HasShape E xs ↔ rows E = BMSZ.Orbit.first xs ∧ HasShape E.tail xs.tail := by
  constructor
  · intro h
    refine ⟨?_,fun i ↦ ?_⟩
    · rw [← first_cols]; exact h 0
    · rw [← tail_cols,← get_tail,← get_tail,h]
  · rintro ⟨hh,ht⟩ (_|i)
    · rw [← first_cols] at hh; exact hh
    · rw [get_tail,tail_cols,ht,get_tail]

theorem point_of_no_rows (h : rows E = 0) : point E = point [] := by
  induction E with
  | nil => rfl
  | cons z E ih =>
    rw [rows] at h
    have hz : z = (0,0) := Prod.ext (by dsimp; omega) (by dsimp; omega)
    rw [hz]
    exact (point_cons (ih (by omega)) _).trans (point_pad [])

theorem Columns.height (hc : Columns a b xs) (he : BMSZ.Orbit.first xs % 2 = 0) :
    BMSZ.Orbit.first xs = 2 * first b := by
  cases n with
  | zero => exact hc 0
  | succ n =>
    rw [first,hc.1]
    split <;> first | rfl | rw [hc.1,ite_eq_right (by assumption)] at he; omega

theorem Columns.regular {a b : Fin (n+1) → ℕ} (hc : Columns a b xs)
    (he : BMSZ.Orbit.first xs % 2 = 0) :
    a 0 ≤ b 0 ∧ BMSZ.Orbit.first xs = 2*b 0 ∧ BMSZ.Orbit.second xs = 2*a 0 := by
  have h := hc.height he
  rw [first] at h
  have hle : a 0 ≤ b 0 := by
    by_contra hn
    rw [hc.1,ite_eq_right hn] at h
    omega
  exact ⟨hle,h,by rw [hc.2.1,ite_eq_left hle]⟩

/-- Forgetting the (nonnegative) integer notation used by the iterated lift. -/
def signedC (a b : Fin n → ℕ) (r : Splits a b) : SYD :=
  ILS.unmark (rowsC a b fun i ↦ (r i).val)

def signedD (m : ℕ) (a b : Fin n → ℕ) (r : Splits a b) : SYD :=
  ILS.unmark (rowsD m a b fun i ↦ (r i).val)

def Splits.rest {a b : Fin (n+1) → ℕ} (r : Splits a b) : Splits (drop a) (drop b) :=
  fun i ↦ r i.succ

theorem signedC_step {a b : Fin (n+1) → ℕ} (r : Splits a b) :
    signedC a b r =
      (2*(r 0).val,2*(b 0-a 0-(r 0).val)) ::
      eqPair (a 0-first (drop b)) :: signedC (drop a) (drop b) r.rest := by
  simp only [signedC,rowsC,ILS.unmark,List.map_cons,Int.natAbs_natCast]
  rfl

theorem signedD_step (r : Splits a b) :
    signedD m a b r = eqPair (m-first b) :: signedC a b r := by
  simp only [signedD,signedC,rowsD,ILS.unmark,List.map_cons,Int.natAbs_natCast]
  rfl

theorem signedC_injective (a b : Fin n → ℕ) :
    Function.Injective fun r ↦ point (signedC a b r) := by
  induction n with
  | zero => exact fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i
  | succ n ih =>
    intro r t he
    simp only [signedC_step] at he
    have hh := congrArg Prod.fst (point_head he)
    simp only [hd_cons] at hh
    have ht := ih _ _ (point_tail (point_tail he))
    funext i
    cases i using Fin.cases with
    | zero => exact Fin.ext (by omega)
    | succ i => exact congrFun ht i

theorem signedD_injective (m : ℕ) (a b : Fin n → ℕ) :
    Function.Injective fun r ↦ point (signedD m a b r) := by
  intro r t he
  simp only [signedD_step] at he
  exact signedC_injective _ _ (point_tail he)

theorem first_bound {a b : Fin (n+1) → ℕ} (hs : Separated a b) : first (drop b) ≤ a 0 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact hs 0 (Fin.succ 0) (Fin.succ_pos _)

theorem signedC_spec (hs : Separated a b) (hc : Columns a b xs) (r : Splits a b) :
    Typed .Cstar (signedC a b r) ∧ HasShape (signedC a b r) xs ∧
      rows (signedC a b r) = 2*first b := by
  induction n generalizing xs with
  | zero => exact ⟨trivial,fun i ↦ by rw [hc i]; simp [signedC,rowsC,ILS.unmark,cols],rfl⟩
  | succ n ih =>
    obtain ⟨ht,hc',hd⟩ := ih hs.rest hc.2.2 r.rest
    have hb := first_bound hs
    have hr := (r 0).isLt
    have hle : a 0 ≤ b 0 := by omega
    have ht' : RowOK .Cstar (2*(r 0).val,2*(b 0-a 0-(r 0).val)) := by
      simp [RowOK,BMSZ.Orbit.oddFree,BMSZ.Orbit.quaternionic,bothEven]
    rw [signedC_step]
    refine ⟨⟨ht',rfl,ht⟩,shape_step.mpr ⟨?_,shape_step.mpr ⟨?_,hc'⟩⟩,?_⟩
    · rw [hc.1,ite_eq_left hle]
      simp only [rows,eqPair]; omega
    · rw [BMSZ.Orbit.first_tail,hc.2.1,ite_eq_left hle]
      simp only [List.tail_cons,rows,eqPair]; omega
    · simp only [show first b = b 0 from rfl,rows,eqPair]; omega


theorem signedD_spec (hs : Separated a b) (hc : Columns a b xs.tail)
    (hh : BMSZ.Orbit.first xs = 2*m) (hl : ∀ i, b i ≤ leftD m a i) (r : Splits a b) :
    Typed .Dstar (signedD m a b r) ∧ HasShape (signedD m a b r) xs := by
  have hb : first b ≤ m := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ _ => exact hl 0
  obtain ⟨ht,hc',hd⟩ := signedC_spec hs hc r
  rw [signedD_step]
  refine ⟨⟨rfl,ht⟩,shape_step.mpr ⟨?_,hc'⟩⟩
  rw [hh]
  simp only [rows,eqPair]; omega

theorem row_pair_D (he : Typed .Dstar E) (hh : rows E = 2*m) (ht : rows E.tail = 2*x) :
    hd E = eqPair (m-x) := by
  have ha : (hd E).1 = (hd E).2 := he.head
  have := rows_split E
  exact Prod.ext (by simp only [eqPair]; omega) (by simp only [eqPair]; omega)

theorem signedC_surj (hs : Separated a b) (hc : Columns a b xs)
    (ht : Typed .Cstar E) (he : HasShape E xs) :
    ∃ r, point (signedC a b r) = point E := by
  induction n generalizing E xs with
  | zero =>
    have hr : rows E = 0 := (shape_step.mp he).1.trans (hc 0)
    exact ⟨fun i ↦ Fin.elim0 i,(point_of_no_rows hr).symm⟩
  | succ n ih =>
    obtain ⟨h₁,h₁'⟩ := shape_step.mp he
    obtain ⟨h₂,h₂'⟩ := shape_step.mp h₁'
    have ht' : Typed .Cstar E.tail.tail := ht.tail.tail
    obtain ⟨r,hr⟩ := ih hs.rest hc.2.2 ht' h₂'
    have h₃ : rows E.tail.tail = 2 * first (drop b) :=
      (rows_congr hr).symm.trans (signedC_spec hs.rest hc.2.2 r).2.2
    obtain ⟨hle,hb,ha⟩ := hc.regular (by rw [← h₁]; exact ht.rows_even rfl)
    rw [hb] at h₁
    rw [BMSZ.Orbit.first_tail,ha] at h₂
    have hh := row_pair_D ht.tail h₂ h₃
    have hp : bothEven (hd E) := ht.head rfl
    obtain ⟨hp₁,hp₂⟩ := hp
    have hsize := rows_split E
    let t : Fin (b 0+1-a 0) := ⟨(hd E).1/2,by omega⟩
    let u : Splits a b := Fin.cons (α := fun i ↦ Fin (b i+1-a i)) t r
    have hu : (2*(u 0).val,2*(b 0-a 0-(u 0).val)) = hd E := by
      change (2*((hd E).1/2),2*(b 0-a 0-((hd E).1/2))) = hd E
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    refine ⟨u,?_⟩
    rw [signedC_step,hu,← hh]
    have hp' : point (signedC (drop a) (drop b) u.rest) = point E.tail.tail := hr
    exact (point_cons ((point_cons hp' _).trans (point_pad _)) _).trans (point_pad E)

theorem signedD_surj (hs : Separated a b) (hc : Columns a b xs.tail)
    (hh : BMSZ.Orbit.first xs = 2*m) (ht : Typed .Dstar E) (he : HasShape E xs) :
    ∃ r, point (signedD m a b r) = point E := by
  obtain ⟨h₁,h₂⟩ := shape_step.mp he
  obtain ⟨r,hr⟩ := signedC_surj hs hc ht.tail h₂
  have h₃ := (rows_congr hr).symm.trans (signedC_spec hs hc r).2.2
  have ha := row_pair_D ht (h₁.trans hh) h₃
  refine ⟨r,?_⟩
  rw [signedD_step,← ha]
  exact (point_cons hr _).trans (point_pad E)

end Quaternionic
