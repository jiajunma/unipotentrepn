import CombUnipotent.Analysis.CartanLieTriangles

/-! # Dimension identities for all six real forms -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

open Module Finset

theorem twice_choose (n : ℕ) : n.choose 2 + n.choose 2 + n = n * n := by
  have h := Finset.sum_range_id_mul_two n
  rw [sum_range_id,← Nat.choose_two_right] at h
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel] at h
    nlinarith

theorem lowered (n : ℕ) : n * (n-1) + n = n * n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [Nat.add_sub_cancel]
    ring

theorem common (a b : ℕ) :
    let n := min a b
    n * (n - 1) + n * ((a - b) + (b - a)) + n = a * b := by
  dsimp
  rcases le_total a b with h|h
  · rw [min_eq_left h,Nat.sub_eq_zero_of_le h,zero_add,
      Nat.mul_sub_left_distrib a b a]
    have := Nat.mul_le_mul_left a h
    have := lowered a
    omega
  rw [min_eq_right h,Nat.sub_eq_zero_of_le h,add_zero,Nat.mul_sub_left_distrib b a b,mul_comm a b]
  have := Nat.mul_le_mul_left b h
  have := lowered b
  omega

theorem same_count (R : Signature) (h : grading R = 1) :
    R.p * R.q = Fintype.card R.Positive + R.rank := by
  have hv := R.valid
  rw [card_positive]
  cases e : R.kind <;>
    norm_num [e,grading] at h <;>
    simp [e,Signature.rank,Signature.pair,Signature.short,Signature.long,
      RootDensity.Valid] at hv ⊢
  · exact (common _ _).symm
  · exact (common _ _).symm
  · let a := R.p / 2
    let b := R.q / 2
    have hp : R.p = a*2 := by unfold a; omega
    have hq : R.q = b*2 := by unfold b; omega
    let n := min a b
    change R.p * R.q =
      n * (n-1)*4 + n * (4 * ((a-b)+(b-a)) + 3) + n
    rw [hp,hq]
    have hh : n * (n-1) + n * ((a-b)+(b-a)) + n = a * b := common a b
    nlinarith

theorem split_count (p : ℕ) :
    p.choose 2 + p + (p.choose 2 + p) = p * (p-1) + p + p := by
  have := lowered p
  have := twice_choose p
  omega

theorem skew_count (p : ℕ) :
    p.choose 2 + p.choose 2 =
      p/2 * (p/2-1) * 4 + p/2 * (4*(p%2)+1) + p/2 := by
  let n := p/2
  have hn := lowered n
  have hp := twice_choose p
  have he : p % 2 = 0 ∨ p % 2 = 1 := by omega
  change _ = n * (n-1) * 4 + n * (4*(p%2)+1) + n
  rcases he with he|he
  · have h : p = 2*n := by unfold n; omega
    rw [he]
    nlinarith
  · have h : p = 2*n+1 := by unfold n; omega
    rw [he]
    nlinarith

theorem opposite_count (R : Signature) (h : grading R = -1) :
    Fintype.card (Triangle R.p (diagonal R)) + Fintype.card (Triangle R.q (diagonal R)) =
      Fintype.card R.Positive + R.rank := by
  have hv := R.valid
  rw [card_positive,triangle_card,triangle_card]
  cases e : R.kind <;>
    norm_num [e,grading] at h <;>
    simp [e,diagonal,Signature.rank,Signature.pair,Signature.short,Signature.long,
      RootDensity.Valid] at hv ⊢ <;> rw [← hv]
  · exact split_count _
  · exact split_count _
  · exact skew_count _

theorem Matched.small [FiniteDimensional ℂ V] (hC : Matched C R) : Small C R := by
  unfold Small
  rcases C.d_cases with hd|hd
  · have h := same_dim hd
    have hp : posDim C = R.p := congrArg Prod.fst hC.signature
    have hq : negDim C = R.q := congrArg Prod.snd hC.signature
    rwa [hp,hq,same_count R (hC.d.symm.trans hd)] at h
  have h := opposite_dim hC hd
  rwa [opposite_count R (hC.d.symm.trans hd)] at h

end BMSZ.Analysis.Polar.Lie
