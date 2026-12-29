import CombUnipotent.Howe.TraceWords

/-!
# Power traces detect nilpotence

The characteristic equation rules out a surjective operator in
positive dimension. Passing to its image preserves the traces of
positive powers. This proves sufficiency by induction on dimension.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open LinearMap Polynomial Module

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def zeroTraces (T : Module.End ℂ V) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ finrank ℂ V → trace ℂ V (T ^ m) = 0

theorem zeroTraces.singular [Nontrivial V] {T : Module.End ℂ V} (h : zeroTraces T) :
    T.range ≠ ⊤ := by
  have e := congrArg (trace ℂ V) T.aeval_self_charpoly
  rw [aeval_eq_sum_range,map_sum,map_zero,Finset.sum_range_succ'] at e
  have hz (i : ℕ) (hi : i ∈ Finset.range T.charpoly.natDegree) :
      trace ℂ V (T.charpoly.coeff (i+1) • T ^ (i+1)) = 0 := by
    rw [map_smul,h _ (Nat.succ_pos _) (by
      rw [Finset.mem_range,T.charpoly_natDegree] at hi
      exact hi),smul_zero]
  rw [Finset.sum_eq_zero hz,zero_add,pow_zero,map_smul,trace_one,smul_eq_mul] at e
  have hn : (finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos.ne')
  have he := (mul_eq_zero.mp e).resolve_right hn
  rw [coeff_zero_eq_eval_zero,eval_charpoly,map_zero,zero_sub,LinearMap.det_eq_zero_iff_ker_ne_bot] at he
  intro hr
  have hT := LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp hr)
  exact he (LinearMap.ker_eq_bot.mpr (fun x y hxy ↦ hT (neg_injective (by simpa using hxy))))

variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem power_cross (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] V) (n : ℕ) :
    (g ∘ₗ f) ^ (n+1) = g ∘ₗ ((f ∘ₗ g) ^ n) ∘ₗ f := by
  induction n with
  | zero => rw [pow_one,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ,ih,pow_succ]
    rfl

theorem trace_cross (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] V) (n : ℕ) :
    trace ℂ V ((g ∘ₗ f) ^ (n+1)) = trace ℂ W ((f ∘ₗ g) ^ (n+1)) := by
  rw [power_cross,trace_comp_comm',pow_succ]
  rfl

theorem zeroTraces.nilpotent {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {T : Module.End ℂ U} (h : zeroTraces T) :
    IsNilpotent T := by
  cases subsingleton_or_nontrivial U with
  | inl hV => exact ⟨1,LinearMap.ext fun _ ↦ hV.elim _ _⟩
  | inr hV =>
    let g := T.range.subtype
    let f := T.rangeRestrict
    have lt := Submodule.finrank_lt h.singular
    have e : g ∘ₗ f = T := rfl
    have hz : zeroTraces (f ∘ₗ g) := by
      rintro (_|m) hm hb
      · exact (Nat.lt_irrefl _ hm).elim
      rw [← trace_cross,e,h _ hm (hb.trans lt.le)]
    obtain ⟨n,hn⟩ := zeroTraces.nilpotent hz
    refine ⟨n+1,?_⟩
    rw [← e,power_cross,hn,LinearMap.zero_comp,LinearMap.comp_zero]
termination_by finrank ℂ U

theorem zeroTraces_iff (T : Module.End ℂ V) : zeroTraces T ↔ IsNilpotent T := by
  refine ⟨zeroTraces.nilpotent,fun h m hm _ ↦ ?_⟩
  exact (LinearMap.isNilpotent_trace_of_isNilpotent (h.pow_of_pos hm.ne')).eq_zero

end BMSZ.Howe.Scale
