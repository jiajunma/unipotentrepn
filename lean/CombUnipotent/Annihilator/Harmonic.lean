import CombUnipotent.Annihilator.Powers

/-!
# The harmonic condition on a finite sum of powers

We use the algebraic test at each centre x. An invariant functional
of the displacement vanishing on constants must kill p(x + ·).
This includes every invariant differential test with zero constant term.
The finite orbit mean gives a way to apply this to operators defined only
on a stable space of polynomials.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module
open scoped Classical

variable {G E : Type} [AddCommGroup E] [Module ℂ E]

def Harmonic (r : G → E → E) (p : E → ℂ) : Prop :=
  ∀ (x : E) (f : Dual ℂ (E → ℂ)), f 1 = 0 → (∀ g q, f (q ∘ r g) = f q) →
    f (fun t ↦ p (x+t)) = 0

namespace Harmonic
variable {r : G → E → E} {p : E → ℂ}

omit [Module ℂ E] in
theorem smul (hp : Harmonic r p) (a : ℂ) : Harmonic r (a • p) := by
  intro x f hz hi
  change f (a • (fun t ↦ p (x+t))) = 0
  rw [map_smul,hp x f hz hi,smul_zero]

theorem expand (p : Dual ℂ E) (d : ℕ) (x : E) (f : Dual ℂ (E → ℂ)) :
    f (fun t ↦ p (x+t)^d) =
      ∑ i ∈ Finset.range (d+1), (p x)^(d-i) * (d.choose i : ℂ) * f ((⇑p : E → ℂ)^i) := by
  have e : (fun t ↦ p (x+t)^d) =
      ∑ i ∈ Finset.range (d+1), ((p x)^(d-i) * (d.choose i : ℂ)) • (⇑p : E → ℂ)^i := by
    funext t
    rw [map_add,add_comm,add_pow,Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply,Pi.pow_apply,smul_eq_mul,mul_comm (p t ^ i),mul_right_comm]
  rw [e,map_sum]
  simp only [map_smul,smul_eq_mul]

/-- The coefficient support may be smaller than a whole orbit. -/
theorem of_orbit {I : Type} [Fintype I] (a : I → ℂ) (v : I → Dual ℂ E)
    (v₀ : Dual ℂ E) (h : ∀ i, a i ≠ 0 → ∃ g, ⇑(v i) = ⇑v₀ ∘ r g)
    (d : ℕ) (hl : ∀ k < d, ∀ x, ∑ i, a i * (v i x)^k = 0) :
    Harmonic r (fun x ↦ ∑ i, a i * (v i x)^d) := by
  intro x f hf hi
  have e : (fun t ↦ ∑ i, a i * (v i (x+t))^d) =
      ∑ i, a i • (fun t ↦ (v i (x+t))^d) := by
    funext t
    rw [Finset.sum_apply]
    rfl
  rw [e,map_sum]
  simp_rw [map_smul,smul_eq_mul,expand,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  by_cases hz : k = 0
  · simp [hz,hf]
  have lt : d-k < d := by have := Finset.mem_range.mp hk; omega
  rw [← zero_mul ((d.choose k : ℂ) * f ((⇑v₀ : E → ℂ)^k)),← hl _ lt x,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases ha : a i = 0
  · simp [ha]
  obtain ⟨g,hg⟩ := h i ha
  have H : f ((⇑(v i) : E → ℂ)^k) = f ((⇑v₀ : E → ℂ)^k) := by
    rw [hg]
    exact hi g ((⇑v₀ : E → ℂ)^k)
  rw [H]
  ring

end Harmonic
end BMSZ.Counting.Continuation.AV
