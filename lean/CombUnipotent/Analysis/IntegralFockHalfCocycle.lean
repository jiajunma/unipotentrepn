import CombUnipotent.Analysis.IntegralFockHalfLine

/-! # A reversed continuous one-parameter multiplier is trivial -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg

structure AxisPhase (c : ℝ → ℝ → Circle) : Prop where
  cont : Continuous fun p : ℝ × ℝ ↦ c p.1 p.2
  left : ∀ s, c 0 s = 1
  right : ∀ s, c s 0 = 1
  assoc : ∀ t u r, c t u * c (t+u) r = c u r * c t (u+r)
  inv : ∀ t, c t (-t) = 1
  reverse : ∀ t u, c (-t) (-u) = c t u

namespace AxisPhase
variable {c : ℝ → ℝ → Circle} (A : AxisPhase c)

include A

theorem add {s t u : ℝ} (hs : c s u = c u s) (ht : c t u = c u t) :
    c (s+t) u = c u (s+t) := by
  refine mul_left_cancel (a := c s t) ?_
  rw [A.assoc,← A.assoc u s t,← hs,add_comm u s,A.assoc,
    ht,add_comm t u]

theorem nat {s u : ℝ} (hs : c s u = c u s) (n : ℕ) : c (n*s) u = c u (n*s) := by
  induction n with
  | zero => simp [A.left,A.right]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul]; exact A.add ih hs

theorem integral {s u : ℝ} (hs : c s u = c u s) (n : ℤ) : c (n*s) u = c u (n*s) := by
  cases n with
  | ofNat m => simpa using A.nat hs m
  | negSucc m =>
    have h : c (-s) u = c u (-s) := by
      have h₁ := A.assoc (-s) s u
      have h₂ := A.assoc u (-s) s
      have h₃ := A.assoc (-s) u s
      rw [neg_add_cancel,A.left,hs,mul_one,add_comm s u] at h₁
      rw [neg_add_cancel,A.right,mul_one,add_comm u (-s)] at h₂
      refine mul_right_cancel (b := c (-s+u) s) ?_
      rw [h₃,← h₁,h₂]
    simpa [add_mul] using A.nat h (m+1)

theorem symmetric (s u : ℝ) : c s u = c u s := by
  by_cases hu : u = 0
  · rw [hu,A.right,A.left]
  have he (x : ℝ) : c (x*u) u = c u (x*u) := by
    have h₁ : Continuous (fun x : ℝ ↦ c (x*u) u) :=
      A.cont.comp ((continuous_id.mul continuous_const).prodMk continuous_const)
    have h₂ : Continuous (fun x : ℝ ↦ c u (x*u)) :=
      A.cont.comp (continuous_const.prodMk (continuous_id.mul continuous_const))
    refine Rat.denseRange_cast.induction_on (p := fun x : ℝ ↦ c (x*u) u = c u (x*u))
      x (isClosed_eq h₁ h₂) ?_
    intro q
    let t := u / q.den
    have hd : (q.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h : c t u = c u t := by
      have h' := A.nat (s := t) (u := t) rfl q.den
      rw [show (q.den:ℝ) * t = u from mul_div_cancel₀ _ hd] at h'
      exact h'.symm
    rw [Rat.cast_def,div_mul_eq_mul_div,mul_div_assoc]
    exact A.integral h q.num
  simpa only [div_mul_cancel₀ _ hu] using he (s/u)

theorem square (s t : ℝ) : c s t * c s t = 1 := by
  have h₁ := A.assoc s t (-(s+t))
  have h₂ := A.assoc t (-t) (-s)
  rw [A.inv,mul_one,show t + -(s+t) = -s by abel,A.inv,mul_one] at h₁
  rw [A.inv,add_neg_cancel,A.left,one_mul,A.reverse,← A.symmetric s t,← neg_add_rev] at h₂
  rw [← h₁] at h₂
  exact h₂.symm

theorem trivial (s t : ℝ) : c s t = 1 := by
  have h (r) : (c r t : ℂ) = 1 ∨ (c r t : ℂ) = -1 :=
    mul_self_eq_one_iff.mp (by rw [← Circle.coe_mul,A.square,Circle.coe_one])
  have hc : Continuous (fun r : ℝ ↦ (c r t : ℂ).re) := Complex.continuous_re.comp
    (continuous_subtypeVal.comp (A.cont.comp (continuous_id.prodMk continuous_const)))
  apply Circle.ext
  rcases h s with e | e
  · exact e
  obtain ⟨r,hr⟩ := intermediate_value_univ s 0 hc
    (show (0:ℝ) ∈ Set.Icc (c s t : ℂ).re (c 0 t : ℂ).re by simp [e,A.left])
  rcases h r with f | f <;> simp [f] at hr

end AxisPhase
end BMSZ.Analysis.Heisenberg
