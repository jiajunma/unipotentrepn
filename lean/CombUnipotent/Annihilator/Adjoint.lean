import CombUnipotent.Annihilator.Inner

/-! # Adjoint exponentials preserve all two-sided ideals -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Polynomial Module
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R]

/-- A polynomial solution of the commutator equation, from u to v. -/
def AdPath (x u v : R) := ∃ p : R[X], p.coeff 0 = u ∧ p.eval 1 = v ∧
  derivative p = C x * p - p * C x

namespace AdPath
variable {x u v w z : R}

theorem scalar (x : R) (c : ℂ) :
    AdPath x (algebraMap ℂ R c) (algebraMap ℂ R c) := by
  refine ⟨C (algebraMap ℂ R c),by simp,by simp,?_⟩
  rw [derivative_C,← C_mul,← C_mul,Algebra.commutes c x,sub_self]

omit [Algebra ℂ R] in
theorem add (a : AdPath x u v) (b : AdPath x w z) : AdPath x (u+w) (v+z) := by
  obtain ⟨p,rfl,rfl,hp⟩ := a
  obtain ⟨q,rfl,rfl,hq⟩ := b
  exact ⟨p+q,by simp,by simp,by rw [map_add,hp,hq,mul_add,add_mul]; abel⟩

omit [Algebra ℂ R] in
theorem mul (a : AdPath x u v) (b : AdPath x w z) : AdPath x (u*w) (v*z) := by
  obtain ⟨p,rfl,rfl,hp⟩ := a
  obtain ⟨q,rfl,rfl,hq⟩ := b
  refine ⟨p*q,by simp [coeff_mul],?_,?_⟩
  · exact map_mul (eval₂RingHom' (RingHom.id R) 1 (fun r ↦ Commute.one_right r)) p q
  · rw [derivative_mul,hp,hq,sub_mul,mul_sub]
    simp only [mul_assoc]
    abel

theorem recurrence (x : R) (p : R[X]) :
    derivative p = C x * p - p * C x ↔
    ∀ n : ℕ, ((n : ℂ)+1) • p.coeff (n+1) = x * p.coeff n - p.coeff n * x := by
  rw [AddMonoidAlgebra.ext_iff,DFunLike.ext_iff]
  apply forall_congr'
  intro n
  rw [coeff_derivative,coeff_sub,coeff_C_mul,coeff_mul_C,
    Algebra.smul_def,map_add (algebraMap ℂ R),map_natCast (algebraMap ℂ R),map_one (algebraMap ℂ R)]
  rw [← Nat.cast_succ, (Nat.cast_commute (n+1) (p.coeff (n+1))).eq]

theorem preserves (a : AdPath x u v) (J : TwoSidedIdeal R) (h : u ∈ J) : v ∈ J := by
  obtain ⟨p,rfl,rfl,hp⟩ := a
  have hc (n : ℕ) : p.coeff n ∈ J := by
    induction n with
    | zero => exact h
    | succ n ih =>
      have he := (recurrence x p).mp hp n
      have hm : ((n : ℂ) + 1) • p.coeff (n+1) ∈ J := by
        rw [he]
        exact J.sub_mem (J.mul_mem_left _ _ ih) (J.mul_mem_right _ _ ih)
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      have hs : ((n : ℂ)+1)⁻¹ • (((n : ℂ)+1) • p.coeff (n+1)) ∈ J := by
        rw [Algebra.smul_def]
        exact J.mul_mem_left _ _ hm
      rwa [inv_smul_smul₀ hn] at hs
  rw [eval_eq_sum,Polynomial.sum]
  exact J.asIdeal.sum_mem (fun n _ ↦ J.mul_mem_right _ _ (hc n))

end AdPath

/-- Compose the rightmost adjoint exponential first. -/
def AdSteps : List R → R → R → Prop
  | [], u, v => u = v
  | x :: l, u, v => ∃ t, AdSteps l u t ∧ AdPath x t v

namespace AdSteps
variable {xs : List R} {u v w z : R}

theorem scalar (xs : List R) (c : ℂ) :
    AdSteps xs (algebraMap ℂ R c) (algebraMap ℂ R c) := by
  induction xs with
  | nil => rfl
  | cons x l ih => exact ⟨_,ih,AdPath.scalar x c⟩

omit [Algebra ℂ R] in
theorem add (a : AdSteps xs u v) (b : AdSteps xs w z) : AdSteps xs (u+w) (v+z) := by
  induction xs generalizing v z with
  | nil => exact congrArg₂ (· + ·) (show u = v from a) (show w = z from b)
  | cons x l ih =>
    obtain ⟨_,h,k⟩ := a
    obtain ⟨_,f,g⟩ := b
    exact ⟨_,ih h f,k.add g⟩

omit [Algebra ℂ R] in
theorem mul (a : AdSteps xs u v) (b : AdSteps xs w z) : AdSteps xs (u*w) (v*z) := by
  induction xs generalizing v z with
  | nil => exact congrArg₂ (· * ·) (show u = v from a) (show w = z from b)
  | cons x l ih =>
    obtain ⟨_,h,k⟩ := a
    obtain ⟨_,f,g⟩ := b
    exact ⟨_,ih h f,k.mul g⟩

theorem preserves (a : AdSteps xs u v) (J : TwoSidedIdeal R) (h : u ∈ J) : v ∈ J := by
  induction xs generalizing v with
  | nil => exact (show u = v from a) ▸ h
  | cons x l ih =>
    obtain ⟨_,f,g⟩ := a
    exact g.preserves J (ih f)

end AdSteps

namespace LieData
attribute [local instance 2000] LieRing.ofAssociativeRing
variable (D : LieData)

theorem bracket_gen (x y : D.L) :
    D.gen (LieAlgebra.ad ℂ D.L x y) = D.gen x * D.gen y - D.gen y * D.gen x :=
  (LieHom.map_lie (UniversalEnvelopingAlgebra.ι ℂ) x y).trans
    (LieRing.of_associative_ring_bracket _ _)

/-- Each coefficient of exp(t ad x)y is the corresponding divided power.
Nilpotence also handles the coefficient at the truncation index. -/
theorem gen_exponential (x y : D.L) (N : ℕ) (hn : (LieAlgebra.ad ℂ D.L x)^N = 0) :
    AdPath (D.gen x) (D.gen y) (D.gen (D.exponential (x,N) y)) := by
  let a := LieAlgebra.ad ℂ D.L x
  let f (i : ℕ) := ((i.factorial : ℂ)⁻¹) • D.gen ((a^i) y)
  let p := ∑ i ∈ Finset.range N, monomial i (f i)
  have hc (n : ℕ) : p.coeff n = f n := by
    simp only [p,finsetSum_coeff,coeff_monomial]
    rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · intro h
      have hz : a^n = 0 := pow_eq_zero_of_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr h)) hn
      simp [f,hz]
  refine ⟨p,by rw [hc]; simp [f],?_,(AdPath.recurrence _ _).mpr ?_⟩
  · simp [p,f,exponential,eval_finsetSum,LinearMap.sum_apply,LinearMap.smul_apply,a]
  · intro n
    rw [hc,hc]
    have e : ((n : ℂ) + 1) * (((n+1).factorial : ℂ)⁻¹) = (n.factorial : ℂ)⁻¹ := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_inv]
      have hn' : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      rw [← mul_assoc,mul_inv_cancel₀ hn',one_mul]
    simp only [f,smul_smul,e,pow_succ' a n,mul_apply_eq_comp]
    rw [mul_smul_comm,smul_mul_assoc,← smul_sub,D.bracket_gen]

theorem gen_steps (l : List (D.L × ℕ))
    (h : ∀ p ∈ l, (LieAlgebra.ad ℂ D.L p.1)^p.2 = 0) (y : D.L) :
    AdSteps (l.map fun p ↦ D.gen p.1) (D.gen y) (D.gen ((l.map D.exponential).prod y)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    refine ⟨_,ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb)),?_⟩
    rw [List.map_cons,List.prod_cons,mul_apply_eq_comp]
    exact D.gen_exponential p.1 _ p.2 (h p List.mem_cons_self)

theorem innerStability : InnerStability D := by
  rintro a t ⟨l,hn,rfl⟩ ht J u hu
  have h : u ∈ Algebra.adjoin ℂ (Set.range D.gen) := by
    have he : Algebra.adjoin ℂ (Set.range D.gen) = ⊤ := enveloping_generated D.L
    rw [he]
    trivial
  suffices AdSteps (l.map fun p ↦ D.gen p.1) u (t u) from this.preserves J hu
  clear hu
  induction h using Algebra.adjoin_induction with
  | mem r hr =>
    obtain ⟨x,rfl⟩ := hr
    rw [ht]
    exact D.gen_steps l hn x
  | algebraMap c => rw [AlgEquiv.commutes]; exact AdSteps.scalar _ c
  | add r s _ _ ih jh => rw [map_add]; exact ih.add jh
  | mul r s _ _ ih jh => rw [map_mul]; exact ih.mul jh

end LieData

end BMSZ.Counting.Continuation.AV
