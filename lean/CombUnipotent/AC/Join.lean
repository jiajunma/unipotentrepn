import CombUnipotent.AC.SkewLine

/-! # One skew line for all four transfers between two sets of rows

The strings have lengths n+1 and m+1. The incoming short string is B.f,
its partner is B.e, the receiving long string is A.e and the partner
is A.f. The two partners of a single string coincide.
-/

noncomputable section
namespace BMSZ.AC.Rows.Join
open LinearMap Module ClassicalSpace Orbit
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n m : ℕ} {o a b : Bool}
  (A : Block V o a n) (B : Block W o b m) (z : ℂ)

def form : ClassicalSpace (V × W) :=
  A.P.signedSum B.P (B.he.trans A.he.symm) (B.hd.trans A.hd.symm)

def dir := bridge (form A B) (0,B.e 0) (A.e n,0)
def change := A.T.prodMap B.T + z • dir A B

def t := -z * B.P.B (B.e 0) (B.f m)
def u := -z * (A.P.ε * A.P.B (A.e n) (A.f 0))

theorem t_ne (hz : z ≠ 0) : t B z ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr hz) B.base

theorem u_ne (hz : z ≠ 0) : u A z ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr hz)
    (mul_ne_zero (left_ne_zero_of_mul_eq_one A.P.ε_sq) A.peak_ne)

theorem left (x : V) :
    change A B z (x,0) =
      (A.T x,0) + (-z * (A.P.ε * A.P.B (A.e n) x)) • (0,B.e 0) := by
  rw [change, LinearMap.add_apply, LinearMap.smul_apply, dir, bridge_apply]
  change (A.T x,B.T 0) + z •
    ((A.P.B 0 x - B.P.B (B.e 0) 0) • (A.e n,(0 : W)) -
    (A.P.ε * (A.P.B (A.e n) x - B.P.B 0 0)) • ((0 : V),B.e 0)) = _
  simp only [map_zero, LinearMap.zero_apply, sub_zero, zero_smul, zero_sub, smul_neg, smul_smul,
    neg_mul, neg_smul]

theorem right (y : W) :
    change A B z (0,y) =
      (0,B.T y) + (-z * B.P.B (B.e 0) y) • (A.e n,0) := by
  rw [change, LinearMap.add_apply, LinearMap.smul_apply, dir, bridge_apply]
  change (A.T 0,B.T y) + z •
    ((A.P.B 0 0 - B.P.B (B.e 0) y) • (A.e n,(0 : W)) -
    (A.P.ε * (A.P.B (A.e n) 0 - B.P.B 0 y)) • ((0 : V),B.e 0)) = _
  simp only [map_zero, LinearMap.zero_apply, zero_sub, sub_zero, mul_zero, zero_smul, neg_smul,
    smul_neg, smul_smul, neg_mul]

theorem long_ladder : Ladder (change A B z) (fun i ↦ (A.e i,0)) n := by
  intro i hi
  have he : A.P.B (A.e n) (A.e (i+1)) = 0 := by
    cases a
    · simpa only [A.same rfl] using A.hi i hi
    · exact A.nullhi rfl (i+1) hi
  rw [left, A.de i hi, he, mul_zero, mul_zero, zero_smul, add_zero]

theorem partner_ladder : Ladder (change A B z) (fun i ↦ (A.f i,0)) n := by
  intro i hi
  rw [left, A.df i hi, A.hi i hi, mul_zero, mul_zero, zero_smul, add_zero]

theorem long_end (ha : a = true) : change A B z (A.e 0,0) = 0 := by
  rw [left, A.ze, A.nullhi ha 0 (by omega), mul_zero, mul_zero, zero_smul, add_zero]
  rfl

theorem partner_end : change A B z (A.f 0,0) = u A z • (0,B.e 0) := by
  rw [left, A.zf]
  exact zero_add _

theorem upper (i : ℕ) (hi : i < m) :
    change A B z (0,B.f i) = (0,B.T (B.f i)) := by
  rw [right, B.lo i hi, mul_zero, zero_smul, add_zero]

theorem short_ladder : Ladder (change A B z) (fun i ↦ (0,B.f i)) (m-1) := by
  intro i hi
  rw [upper A B z _ (by omega), B.df i (by omega)]

theorem short_end (hm : 0 < m) : change A B z (0,B.f 0) = 0 := by
  rw [upper A B z 0 hm, B.zf]
  rfl

/-- The original short part has died by the time the long string reaches
its end. This calculation allows an original short string of length one. -/
theorem incoming (hn : m ≤ n) :
    (change A B z ^ (n+1)) (0,B.f m) = t B z • (A.e 0,0) := by
  have hv : (change A B z ^ n) (0,B.T (B.f m)) = 0 := by
    apply range_of_power hn
    cases m with
    | zero => rw [B.zf]; rfl
    | succ m =>
      rw [B.df m (by omega), pow_succ', Module.End.mul_eq_comp, comp_apply]
      have e := (short_ladder A B z).bottom (j := m) (by omega)
      rw [e, short_end A B z (by omega)]
  rw [pow_succ, Module.End.mul_eq_comp, comp_apply, right, map_add, hv, zero_add, map_smul]
  exact congrArg (t B z • ·) ((long_ladder A B z).bottom le_rfl)

def r (b : Bool) (m : ℕ) : ℕ := if b then m else m-1

theorem bottom_untouched (hm : b = false → 0 < m) :
    change A B z (0,B.e 0) = 0 := by
  cases b with
  | false => simpa only [B.same rfl] using short_end A B z (hm rfl)
  | true =>
    rw [right, B.ze, B.nulllo rfl 0 (by omega), mul_zero, zero_smul, add_zero]
    rfl

theorem short_other (i : ℕ) (hi : i < r b m) :
    change A B z (0,B.e (i+1)) = (0,B.e i) := by
  have h : i < m := by unfold r at hi; split at hi <;> omega
  have he : B.P.B (B.e 0) (B.e (i+1)) = 0 := by
    cases b
    · simpa only [B.same rfl] using B.lo (i+1) (by simp [r] at hi; omega)
    · exact B.nulllo rfl _ h
  rw [right, B.de i h, he, mul_zero, zero_smul, add_zero]

def corrected (i : ℕ) : V × W := u A z • (0,B.e (i+1)) - (A.f i,0)

theorem corrected_end (hn : m ≤ n) (hr : 0 < r b m) :
    EndAt (change A B z) (r b m) (corrected A B z 0) := by
  have hmn : r b m ≤ n := by unfold r; split <;> omega
  have step : Ladder (change A B z) (corrected A B z) (r b m - 1) := by
    intro i hi
    have e := partner_ladder A B z i (by omega)
    dsimp only at e
    rw [corrected, map_sub, map_smul, short_other A B z _ (by omega), e]
    rfl
  refine ⟨?_, corrected A B z (r b m - 1), step.bottom le_rfl⟩
  rw [corrected, map_sub, map_smul, short_other A B z 0 hr, partner_end, sub_self]

end BMSZ.AC.Rows.Join
