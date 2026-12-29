import CombUnipotent.Howe.Components

/-!
# Selecting terms of an invariant kernel

For a kernel going from degree i to degree j with i ≤ j, any
contributing term either has a pure output factor or is a power of
the mixed term in equal degree. Work inside a test submodule to
avoid introducing multinomial coefficients.
-/

noncomputable section
namespace BMSZ.Howe

theorem trinomial_mem {X : Type*} (a b c : X → ℂ) (n : ℕ) {S : Submodule ℂ (X → ℂ)}
    (h : ∀ u v w : ℕ, u+v+w = n → a^u * b^v * c^w ∈ S) : (a+b+c)^n ∈ S := by
  induction n generalizing S with
  | zero => simpa using h 0 0 0 rfl
  | succ n ih =>
    rw [pow_succ']
    refine ih (S := S.comap (LinearMap.mul ℂ _ (a+b+c))) ?_
    intro u v w he
    change (a+b+c) * (a^u * b^v * c^w) ∈ S
    rw [add_mul, add_mul]
    refine S.add_mem (S.add_mem ?_ ?_) ?_
    · convert h (u+1) v w (by omega) using 1
      ring
    · convert h u (v+1) w (by omega) using 1
      ring
    · convert h u v (w+1) (by omega) using 1
      ring

namespace Split
open Module

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (P : Split E)
  {G : Set (End ℂ E)} {a b c : E → ℂ}

theorem fixed_three (ha : a ∈ P.fixedGrade G 2 0) (hb : b ∈ P.fixedGrade G 1 1)
    (hc : c ∈ P.fixedGrade G 0 2) (u v w : ℕ) :
    a^u * b^v * c^w ∈ P.fixedGrade G (2*u+v) (v+2*w) := by
  simpa only [zero_mul, one_mul, zero_add, add_zero] using
    P.fixed_mul (P.fixed_mul (P.fixed_pow ha u) (P.fixed_pow hb v)) (P.fixed_pow hc w)

variable {i j : ℕ} {S : Submodule ℂ (E → ℂ)}
  (hG : P.Stable G) (hij : i ≤ j)
  (raise : 2 ≤ j → ∀ q ∈ invariant G 2, ∀ f ∈ P.fixedGrade G i (j-2), (q ∘ P.neg) * f ∈ S)
  (equal : i = j → ∀ q ∈ invariant G 2, (P.cross q) ^ i ∈ S)

include hG hij raise equal

theorem retain_power {n : ℕ} (hn : i+j = 2*n) (q : E → ℂ) (hq : q ∈ invariant G 2) :
    q ^ n ∈ P.retain S i := by
  obtain ⟨ha, hb, hc, he⟩ := P.three_parts hG hq
  rw [he]
  apply trinomial_mem
  intro u v w h
  refine P.retain_mem (P.fixed_three ha hb hc u v w).1 ?_
  intro hv
  cases w with
  | zero =>
    have hu : u = 0 := by omega
    have hi : v = i := by omega
    simpa only [hu, hi, pow_zero, one_mul, mul_one] using equal (by omega) q hq
  | succ w =>
    rw [pow_succ', ← mul_assoc, mul_comm _ (q ∘ P.neg), mul_assoc]
    apply raise (by omega) q hq
    rw [show i = 2*u+v from hv.symm, show j-2 = v+2*w by omega]
    exact P.fixed_three ha hb hc u v w

theorem select_kernel (hg : QuadraticInvariants G) : P.fixedGrade G i j ≤ S := by
  intro f hf
  have h := P.fixed_total i j hf
  rcases Nat.even_or_odd (i+j) with he | ho
  · obtain ⟨n, hn⟩ := he
    rw [← two_mul] at hn
    rw [hn, hg.1, powers_span] at h
    refine P.of_retain hf.1 ?_
    refine Submodule.span_le.mpr ?_ h
    rintro _ ⟨q, rfl⟩
    exact P.retain_power hG hij raise equal hn q.val q.prop
  rw [hg.2 _ ho, Submodule.mem_bot] at h
  exact h.symm ▸ S.zero_mem

end Split
end BMSZ.Howe
