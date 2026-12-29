import CombUnipotent.Annihilator.Growth

/-!
# A linear bound on iterated derivations

For a family of inner derivations there is no need to commute
the derivations with one another. Their joint vanishing order
is subadditive on products by the Leibniz identity.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module
open scoped Pointwise

namespace IterDegree
variable {A R : Type} [Ring R] [Algebra ℂ R] {f : A → R}

def Bound (f : A → R) (u : R) (n : ℕ) : Prop :=
  ∀ l : List A, n < l.length → iter f u l = 0

theorem linear (f : A → R) (l : List A) : IsLinearMap ℂ (fun u ↦ iter f u l) := by
  induction l with
  | nil =>
    constructor <;> intros <;> rfl
  | cons a l ih =>
    constructor
    · intro x y
      change iter f ((x+y)*f a-f a*(x+y)) l = _
      rw [add_mul,mul_add,add_sub_add_comm]
      exact ih.map_add _ _
    intro c x
    change iter f ((c • x)*f a-f a*(c • x)) l = _
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub]
    exact ih.map_smul _ _

omit [Algebra ℂ R] in
theorem zero (f : A → R) (l : List A) : iter f 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [iter,ih]

theorem Bound.scalar (f : A → R) (c : ℂ) (n : ℕ) : Bound f (algebraMap ℂ R c) n := by
  rintro (_|⟨a,l⟩) h
  · exact (Nat.not_lt_zero n h).elim
  rw [iter,Algebra.commutes c (f a),sub_self,zero]

variable {x y : R} {m n : ℕ}

theorem Bound.add (hx : Bound f x m) (hy : Bound f y m) : Bound f (x+y) m := by
  intro l h
  refine ((linear f l).map_add x y).trans ?_
  change iter f x l + iter f y l = 0
  rw [hx l h,hy l h,add_zero]

theorem Bound.smul (hx : Bound f x m) (c : ℂ) : Bound f (c • x) m := by
  intro l h
  refine ((linear f l).map_smul c x).trans ?_
  change c • iter f x l = 0
  rw [hx l h,smul_zero]

omit [Algebra ℂ R] in
theorem Bound.step (hx : Bound f x (m+1)) (a : A) : Bound f (x*f a-f a*x) m :=
  fun l hl ↦ hx (a::l) (by simpa using hl)

theorem Bound.mul (hx : Bound f x m) (hy : Bound f y n) : Bound f (x*y) (m+n) := by
  intro l
  induction l generalizing x y m n with
  | nil => exact fun h ↦ (Nat.not_lt_zero _ h).elim
  | cons a l ih =>
    intro h
    rw [List.length_cons] at h
    have e : x*y*f a - f a*(x*y) = (x*f a-f a*x)*y + x*(y*f a-f a*y) := by
      rw [sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc]
      abel
    rw [iter,e]
    refine ((linear f l).map_add _ _).trans ?_
    change iter f ((x*f a-f a*x)*y) l + iter f (x*(y*f a-f a*y)) l = 0
    refine Eq.trans (b := (0 : R) + 0) (congrArg₂ (· + ·) ?_ ?_) (add_zero 0)
    · cases m with
      | zero =>
        have he : x*f a-f a*x = 0 := hx [a] (by simp)
        rw [he,zero_mul,zero]
      | succ m => exact ih (hx.step a) hy (by omega)
    cases n with
    | zero =>
      have he : y*f a-f a*y = 0 := hy [a] (by simp)
      rw [he,mul_zero,zero]
    | succ n => exact ih hx (hy.step a) (by omega)

theorem filtered {E : Type} [AddCommGroup E] [Module ℂ E] (P : PBW E R)
    (c : ℕ) (h : ∀ x : E, Bound f (P.gen x).val c)
    (k : ℕ) (u : R) (hu : u ∈ P.filt.V ^ k) : Bound f u (c*k) := by
  have hv (v : R) (hm : v ∈ P.filt.V) : Bound f v c := by
    rw [P.span] at hm
    induction hm using Submodule.span_induction with
    | mem v hm =>
      rcases hm with he | ⟨x,rfl⟩
      · rw [Set.mem_singleton_iff.mp he,← map_one (algebraMap ℂ R)]
        exact Bound.scalar f _ _
      exact h x
    | zero => exact fun l _ ↦ zero f l
    | add _ _ _ _ a b => exact a.add b
    | smul a _ _ b => exact b.smul a
  refine Submodule.pow_induction_on_left' P.filt.V
    (C := fun k u _ ↦ Bound f u (c*k)) (fun a ↦ Bound.scalar f a _)
    (fun _ _ _ _ _ a b ↦ a.add b) ?_ hu
  intro v hm i w _ hw
  rw [Nat.mul_succ,add_comm]
  exact (hv v hm).mul hw

end IterDegree
end BMSZ.Counting.Continuation.AV
