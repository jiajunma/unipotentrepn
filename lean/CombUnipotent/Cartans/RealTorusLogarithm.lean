import CombUnipotent.Cartans.RealTorusExponential

/-! # Factorization by real split signs and exponentials -/

noncomputable section

namespace BMSZ.Counting.RealTorus
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines Complex
variable {t s r : ℕ} {A : Type}

private theorem compact_log {x : ℂ} (hx : x * conj x = 1) :
    log x = -conj (log x) := by
  rw [mul_conj,normSq_eq_norm_sq] at hx
  have he : ‖x‖ ^ 2 = 1 := by exact_mod_cast hx
  have ho : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  exact Complex.ext (by simp [log_re,ho]) (by simp)

def coordinateLog (z : Diagonal t s r A) : Axes t s r A → ℂ
  | .inl (i,false) => log (eval z (inl (i,false)))
  | .inl (i,true) => -conj (log (eval z (inl (i,false))))
  | .inr (.inl k) => log (eval z (inr (inl k)))
  | .inr (.inr a) => ↑(Real.log |(eval z (inr (inr a))).re|)

def lift (z : Diagonal t s r A) : Tangent t s r A :=
  ⟨coordinateLog z,fun _ ↦ rfl,
    fun k ↦ compact_log (eval_compact z k),fun _ ↦ conj_ofReal _⟩

private theorem split_log (z : Diagonal t s r A) (a : A) :
    ((component z a).val : ℂ) * exp ↑(Real.log |(eval z (inr (inr a))).re|) =
      eval z (inr (inr a)) := by
  obtain ⟨x,hx⟩ := conj_eq_iff_real.mp (eval_split z a)
  have hn := eval_ne z (inr (inr a))
  rw [hx] at hn
  have hp : 0 < |x| := abs_pos.mpr (by exact_mod_cast hn)
  unfold component
  rw [hx,ofReal_re,← ofReal_exp,Real.exp_log hp]
  split
  · next h => simp [abs_of_neg h]
  · next h => simp [abs_of_nonneg (le_of_not_gt h)]

/-- Every real diagonal is a split sign matrix times an exponential.
The logarithm is used only pointwise. -/
theorem decomposition (z : Diagonal t s r A) :
    signs t s r (component z) * exponential (lift z) = z := by
  apply diagonal_ext
  intro i
  rw [eval_mul,eval_exp]
  rcases i with ⟨i,_|_⟩|(k|a)
  · exact (one_mul _).trans (exp_log (eval_ne z _))
  · change 1 * exp (-conj (log (eval z (inl (i,false))))) = _
    rw [one_mul,exp_neg,exp_conj,exp_log (eval_ne z _),eval_pair]
  · exact (one_mul _).trans (exp_log (eval_ne z _))
  · exact split_log z a

theorem exponential_orbit (z : Diagonal t s r A) :
    (∃ u, exponential u = z) ↔ component z = 1 := by
  constructor
  · rintro ⟨u,rfl⟩
    simpa using component_form (1 : A → ℤˣ) u
  · intro h
    exact ⟨lift z,by simpa [h] using decomposition z⟩

theorem component_mul (x y : Diagonal t s r A) :
    component (x*y) = component x * component y := by
  apply unique_component (u := lift (x*y)) (v := lift x+lift y)
  rw [decomposition,map_mul,RealTorus.exp_add,mul_mul_mul_comm,decomposition,decomposition]

end BMSZ.Counting.RealTorus
