import CombUnipotent.AC.SkewLine

/-! # The skew line joining an equal pair to two rows of lengths n+2 and n -/

noncomputable section
namespace BMSZ.AC.Rows
open LinearMap Module Orbit ClassicalSpace

namespace Equal
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {o : Bool} {n : ℕ}
  (A : Block V o true n) (z : ℂ)

def change := A.T + z • bridge A.P (A.e 0) (A.e n)
def scalar := z * A.P.B (A.e 0) (A.f n)

theorem scalar_ne (hz : z ≠ 0) : scalar A z ≠ 0 := mul_ne_zero hz A.base

theorem second (h : single (!o) (n+1)) :
    A.P.ε * A.P.B (A.e n) (A.f 0) = -A.P.B (A.e 0) (A.f n) := by
  have he : A.P.ε = -(-1)^n := by
    rw [A.he, ← (single_iff _ _).mp h]
    cases o <;> simp [sign]
  rw [he, A.peak, ← mul_assoc, neg_mul, Orbit.StringSpace.signs, neg_one_mul]

theorem e (i) (hi : i ≤ n) : change A z (A.e i) = A.T (A.e i) := by
  simp only [change, LinearMap.add_apply, LinearMap.smul_apply, bridge_apply, A.nullhi rfl i hi, A.nulllo rfl i hi,
    mul_zero, zero_smul, sub_zero, smul_zero, add_zero]

theorem de : Ladder (change A z) A.e n := fun i hi ↦
  (e A z _ hi).trans (A.de i hi)

theorem df : Ladder (change A z) A.f (n-1) := by
  intro i hi
  rw [change, LinearMap.add_apply, LinearMap.smul_apply, bridge_apply, A.lo _ (by omega), A.hi _ (by omega),
    zero_smul, mul_zero, zero_smul, sub_zero, smul_zero, add_zero, A.df _ (by omega)]

theorem bottom (h : single (!o) (n+1)) (hn : 0 < n) :
    change A z (A.f 0) = scalar A z • A.e 0 := by
  rw [change, LinearMap.add_apply, LinearMap.smul_apply, bridge_apply, A.zf, A.lo _ hn, second A h,
    zero_add, zero_smul, neg_smul, zero_sub, neg_neg, smul_smul]
  rfl

theorem long (h : single (!o) (n+1)) :
    (change A z ^ (n+1)) (A.f n) = (scalar A z + scalar A z) • A.e 0 := by
  cases n with
  | zero =>
    rw [pow_one, change, LinearMap.add_apply, LinearMap.smul_apply, bridge_apply, A.zf, zero_add, second A h,
      neg_smul, sub_neg_eq_add, smul_add, smul_smul, add_smul]
    rfl
  | succ k =>
    have he : change A z (A.f (k+1)) = A.f k + scalar A z • A.e (k+1) := by
      rw [change, LinearMap.add_apply, LinearMap.smul_apply, bridge_apply, A.hi k (by omega), mul_zero, zero_smul,
        sub_zero, A.df k (by omega), smul_smul]
      rfl
    rw [pow_succ, Module.End.mul_eq_comp, comp_apply, he, map_add, map_smul,
      (de A z).bottom le_rfl, pow_succ', Module.End.mul_eq_comp, comp_apply,
      (df A z).bottom (j := k) (by omega), bottom A z h (by omega), add_smul]

theorem short (h : single (!o) (n+1)) (hn : 0 < n) :
    EndAt (change A z) n (A.f 0 - scalar A z • A.e 1) := by
  let v := fun i ↦ A.f i - scalar A z • A.e (i+1)
  have step : Ladder (change A z) v (n-1) := by
    intro i hi
    dsimp only [v]
    rw [map_sub, map_smul, df A z i hi, de A z (i+1) (by omega)]
  refine ⟨?_, v (n-1), step.bottom le_rfl⟩
  rw [map_sub, map_smul, bottom A z h hn, de A z 0 hn, sub_self]

theorem profile [FiniteDimensional ℂ V] (h : single (!o) (n+1)) (hz : z ≠ 0) :
    Profile (change A z) ([n,n+2] : List ℕ) := by
  apply Ends.profile
  · apply Ends.cons (A.P.B (A.e n))
    · intro hn
      refine ⟨_, trivial, short A z h hn, ?_⟩
      rw [map_sub, map_smul, A.nullhi rfl 1 hn, smul_zero, sub_zero]
      exact A.peak_ne
    · apply Ends.cons (A.P.B (A.f n)) _ Ends.nil
      intro _
      refine ⟨A.e 0, ⟨trivial,A.nullhi rfl 0 (by omega)⟩, ⟨?_, ?_⟩, A.other_ne⟩
      · exact (e A z 0 (by omega)).trans A.ze
      · have h₂ : scalar A z + scalar A z ≠ 0 := by
          rw [← two_mul]
          exact mul_ne_zero two_ne_zero (scalar_ne A z hz)
        apply (Submodule.smul_mem_iff _ h₂).mp
        exact ⟨A.f n, long A z h⟩
  · simp [A.dim]
    omega

end Equal

theorem equalize_family (o : Bool) (n : ℕ) (h : single (!o) (n+1)) :
    Family o ([n+1,n+1] : List ℕ) ([n+2,n] : List ℕ) := by
  obtain ⟨V, _, _, _, ⟨A⟩⟩ := block_exists o true n (by simp)
  refine ⟨V, inferInstance, inferInstance, inferInstance, A.P, A.T, bridge A.P (A.e 0) (A.e n),
    A.he, A.hd, A.skew, bridge_skew _ _ _, A.profile, ?_⟩
  intro z hz j
  refine (Equal.profile A z h hz j).trans ?_
  simp [residual, add_comm]

end BMSZ.AC.Rows
