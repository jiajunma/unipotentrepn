import CombUnipotent.Orbit.Eigenflag.LiftHead

/-! # The invariant span of lifted Jordan strings -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

open Jordan

variable {m n : ℕ} {H : ℕ → Submodule ℂ V}
  {f : ∀ n, H n →ₗ[ℂ] V × V} {U : Module.End ℂ (V × V)}

/-- Span of the lifted strings starting at the chosen heads. -/
def lifted_span (U : Module.End ℂ (V × V)) {H : ℕ → Submodule ℂ V}
    (f : ∀ n, H n →ₗ[ℂ] V × V) (m : ℕ) :=
  ⨆ n ∈ Finset.range m, ⨆ i ∈ Finset.range (n+1), range ((U^i) ∘ₗ f n)

omit [FiniteDimensional ℂ V] in
theorem lifted_mem (hn : n < m) (hi : i ≤ n) (x : H n) :
    (U^i) (f n x) ∈ lifted_span U f m := by
  apply member_le (Finset.range m) (fun a ↦ ⨆ b ∈ Finset.range (a+1), range ((U^b) ∘ₗ f a))
    (Finset.mem_range.mpr hn)
  apply member_le (Finset.range (n+1)) (fun b ↦ range ((U^b) ∘ₗ f n))
    (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))
  exact ⟨x,rfl⟩

omit [FiniteDimensional ℂ V] in
theorem lifted_stable (hs : ∀ n x, (U^(n+1)) (f n x) = 0)
    (z) (hz : z ∈ lifted_span U f m) : U z ∈ lifted_span U f m := by
  suffices lifted_span U f m ≤ (lifted_span U f m).comap U from this hz
  refine iSup₂_le fun n hn ↦ iSup₂_le fun j hj ↦ ?_
  rintro _ ⟨x,rfl⟩
  change U ((U^j) (f n x)) ∈ lifted_span U f m
  rw [← mul_apply_eq_comp,← pow_succ']
  rcases (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).lt_or_eq with h|rfl
  · exact lifted_mem (Finset.mem_range.mp hn) h x
  · rw [hs]
    exact Submodule.zero_mem _

theorem lifted_dimension (hh : ∀ i, Head T i (H i)) (ht : T^m = 0)
    (U : Module.End ℂ (V × V)) (f : ∀ n, H n →ₗ[ℂ] V × V) :
    finrank ℂ (lifted_span U f m) ≤ finrank ℂ V := by
  unfold lifted_span
  refine (dim_bound _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans_eq (dimension hh ht))
  refine (dim_bound _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), finrank ℂ (H n) :=
      Finset.sum_le_sum (fun i _ ↦ finrank_range_le _)
    _ = _ := by simp

end BMSZ.Orbit.Eigenflag
