import CombUnipotent.AC.Chains
import CombUnipotent.Orbit.StringShift

/-! # Skew Jordan rows with designated partners

Use the string space and divided-power shift of the orbit library. Index zero
is the kernel end and index n the generating end of a row of length n+1.
-/

noncomputable section
namespace BMSZ.AC.Rows
open Module LinearMap ClassicalSpace Orbit

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V}
  {v : ℕ → V} {n : ℕ} {o a : Bool}

def Ladder (T : Module.End ℂ V) (v : ℕ → V) (n : ℕ) : Prop :=
  ∀ i, i < n → T (v (i+1)) = v i

theorem Ladder.bottom (h : Ladder T v n) {j : ℕ} (hj : j ≤ n) :
    (T ^ j) (v j) = v 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, Module.End.mul_eq_comp, comp_apply, h j hj, ih (by omega)]

theorem Ladder.tail (h : Ladder T v n) (hz : T (v 0) = 0) :
    EndAt T (n+1) (v 0) :=
  ⟨hz, v n, h.bottom le_rfl⟩

def sign (o : Bool) : ℂ := if o then 1 else -1

theorem sign_sq (o : Bool) : sign o * sign o = 1 := by cases o <;> simp [sign]

theorem single_iff (o : Bool) (n : ℕ) :
    single o (n+1) ↔ sign o = (-1 : ℂ)^n := by
  rcases Nat.even_or_odd n with h | h
  · cases o <;> norm_num [single, sign, h.neg_one_pow, Nat.even_add_one, h]
  · cases o <;> norm_num [single, sign, h.neg_one_pow, Nat.odd_add_one, h]

/-- Two rows use opposite isotropic directions. For a single row both
designated vectors agree. -/
structure Block (V : Type*) [AddCommGroup V] [Module ℂ V] (o a : Bool) (n : ℕ) where
  P : ClassicalSpace V
  he : P.ε = sign o
  hd : P.d = sign o
  T : Module.End ℂ V
  skew : T ∈ P.g
  e : ℕ → V
  f : ℕ → V
  dim : finrank ℂ V = (n+1) * (if a then 2 else 1)
  same : a = false → f = e
  de : Ladder T e n
  df : Ladder T f n
  ze : T (e 0) = 0
  zf : T (f 0) = 0
  base : P.B (e 0) (f n) ≠ 0
  peak : P.B (e n) (f 0) = (-1)^n * P.B (e 0) (f n)
  hi : ∀ i, i < n → P.B (e n) (f (i+1)) = 0
  lo : ∀ i, i < n → P.B (e 0) (f i) = 0
  nullhi : a = true → ∀ i, i ≤ n → P.B (e n) (e i) = 0
  nulllo : a = true → ∀ i, i ≤ n → P.B (e 0) (e i) = 0

namespace Block
variable (A : Block V o a n)

theorem peak_ne : A.P.B (A.e n) (A.f 0) ≠ 0 := by
  rw [A.peak]
  exact mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) A.base

theorem other_ne : A.P.B (A.f n) (A.e 0) ≠ 0 := by
  rw [A.P.B_swap]
  exact mul_ne_zero (left_ne_zero_of_mul_eq_one A.P.ε_sq) A.base

def lengths (a : Bool) (n : ℕ) : List ℕ := if a then [n+1, n+1] else [n+1]

theorem profile [FiniteDimensional ℂ V] : Profile A.T (lengths a n) := by
  apply Ends.profile
  · cases a with
    | false =>
      exact Ends.cons (A.P.B (A.e n))
        (fun _ ↦ ⟨A.f 0, trivial, A.df.tail A.zf, A.peak_ne⟩) Ends.nil
    | true =>
      exact Ends.cons (A.P.B (A.e n))
        (fun _ ↦ ⟨A.f 0, trivial, A.df.tail A.zf, A.peak_ne⟩)
        (Ends.cons (A.P.B (A.f n))
          (fun _ ↦ ⟨A.e 0, ⟨trivial,A.nullhi rfl 0 (Nat.zero_le _)⟩, A.de.tail A.ze,
            A.other_ne⟩) Ends.nil)
  · rw [A.dim]
    cases a <;> simp [lengths, mul_two]

end Block

namespace Coordinates
open Orbit.StringSpace

def atHeight (n : ℕ) (v : V) (i : ℕ) : Fin (n+1) → V :=
  if hi : i ≤ n then slot (⟨i, by omega⟩ : Fin (n+1)) v else 0

theorem ladder (n : ℕ) (v : V) : Ladder (shift n) (atHeight n v) n := by
  intro i hi
  rw [atHeight, dite_eq_left (show i+1 ≤ n from hi), atHeight, dite_eq_left hi.le]
  exact lower ⟨i,hi⟩ v

theorem zero (n : ℕ) (v : V) : shift n (atHeight n v 0) = 0 := by
  rw [atHeight, dite_eq_left (Nat.zero_le _)]
  exact first v

theorem entry (D : ClassicalSpace V) (x y : V) (i j : Fin (n+1)) :
    (space D n).B (atHeight n x i.val) (atHeight n y j.val) =
      if i.rev = j then weight i * D.B x y else 0 := by
  rw [atHeight, dite_eq_left (Nat.le_of_lt_succ i.isLt), atHeight, dite_eq_left (Nat.le_of_lt_succ j.isLt)]
  change pairing D n (slot i x) (slot j y) = _
  rw [pairing_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · by_cases h : i.rev = j <;> simp [slot, h]
  · intro k _ hk
    simp [slot, hk]

set_option maxHeartbeats 600000 in
/-- The construction for any one- or two-dimensional multiplicity space. -/
def make [FiniteDimensional ℂ V] (D : ClassicalSpace V) (x y : V)
    (hε : D.ε * (-1)^n = sign o) (hd : D.d = D.ε)
    (hdim : finrank ℂ V = if a then 2 else 1)
    (hxy : D.B x y ≠ 0) (hs : a = false → y = x) (ht : a = true → D.B x x = 0) :
    Block (Fin (n+1) → V) o a n where
  P := space D n
  he := hε
  hd := show D.d * (-1)^n = sign o by rw [hd,hε]
  T := shift n
  skew := skew D n
  e := atHeight n x
  f := atHeight n y
  dim := by
    rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hdim]
  same h := by rw [hs h]
  de := ladder _ _
  df := ladder _ _
  ze := zero _ _
  zf := zero _ _
  base := by
    have h := entry D x y (0 : Fin (n+1)) (Fin.last n)
    rw [Fin.rev_zero, ite_eq_left rfl] at h
    intro he
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one (sq (0 : Fin (n+1)))) hxy (h.symm.trans he)
  peak := by
    have h := entry D x y (0 : Fin (n+1)) (Fin.last n)
    have k := entry D x y (Fin.last n) 0
    rw [Fin.rev_zero, ite_eq_left rfl] at h
    rw [Fin.rev_last, ite_eq_left rfl] at k
    have hr : weight (Fin.last n) = (-1)^n * weight (0 : Fin (n+1)) := by
      simpa only [Fin.rev_zero] using reverse (0 : Fin (n+1))
    rw [hr, mul_assoc] at k
    exact k.trans (congrArg ((-1 : ℂ)^n * ·) h.symm)
  hi i hi := by
    have h := entry D x y (Fin.last n) (⟨i,hi⟩ : Fin n).succ
    rw [Fin.rev_last, ite_eq_right (Fin.succ_ne_zero _).symm] at h
    exact h
  lo i hi := by
    have h := entry D x y 0 (⟨i,hi⟩ : Fin n).castSucc
    rw [Fin.rev_zero, ite_eq_right (Fin.castSucc_ne_last _).symm] at h
    exact h
  nullhi ha i hi := by
    have h := entry D x x (Fin.last n) ⟨i,by omega⟩
    simp only [ht ha, mul_zero, ite_self] at h
    exact h
  nulllo ha i hi := by
    have h := entry D x x (0 : Fin (n+1)) ⟨i,by omega⟩
    simp only [ht ha, mul_zero, ite_self] at h
    exact h

end Coordinates

/-- Single chains have the allowed parity. A pair of isotropic chains
exists for either parity, using a symmetric or alternating plane. -/
theorem block_exists (o a : Bool) (n : ℕ) (ha : a = false → single o (n+1)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V),
      Nonempty (Block V o a n) := by
  let w : Coord 1 := fun _ ↦ 1
  have hw : w ⬝ᵥ w = 1 := by simp [dotProduct, w]
  have h₁ : finrank ℂ (Coord 1) = 1 := by simp [Coord]
  have h₂ : finrank ℂ (Coord 1 × Coord 1) = 2 := by rw [finrank_prod, h₁]
  cases a with
  | false =>
    refine ⟨Fin (n+1) → Coord 1, inferInstance, inferInstance, inferInstance,
      ⟨Coordinates.make (compactOrthogonal 1) w w ?_ rfl h₁ ?_ (fun _ ↦ rfl) (by simp)⟩⟩
    · change 1 * (-1)^n = sign o
      rw [one_mul, (single_iff o n).mp (ha rfl)]
    · exact show w ⬝ᵥ w ≠ 0 by rw [hw]; exact one_ne_zero
  | true =>
    refine ⟨Fin (n+1) → Coord 1 × Coord 1, inferInstance, inferInstance, inferInstance, ?_⟩
    by_cases he : sign o = (-1)^n
    · refine ⟨Coordinates.make (ClassicalSpace.orthogonal 1 1) (w,w) (w,-w)
        (show 1 * (-1)^n = sign o by rw [one_mul, he]) rfl h₂ ?_ (by simp) ?_⟩
      · change w ⬝ᵥ w - w ⬝ᵥ (-w) ≠ 0
        rw [dotProduct_neg, hw]
        norm_num
      · intro _
        exact sub_self (w ⬝ᵥ w)
    · have he' : (-1 : ℂ) * (-1)^n = sign o := by
        have hk := mul_self_eq_one_iff.mp (sign_sq o)
        have hp := mul_self_eq_one_iff.mp (Orbit.StringSpace.signs n)
        rcases hk with h|h <;> rcases hp with h'|h' <;> rw [h,h'] at he ⊢ <;> norm_num at *
      refine ⟨Coordinates.make (symplectic 1) (w,0) (0,w) he' rfl h₂ ?_ (by simp) ?_⟩
      · change w ⬝ᵥ w - (0 : Coord 1) ⬝ᵥ 0 ≠ 0
        simp [hw]
      · intro _
        change w ⬝ᵥ (0 : Coord 1) - (0 : Coord 1) ⬝ᵥ w = 0
        simp

end BMSZ.AC.Rows
