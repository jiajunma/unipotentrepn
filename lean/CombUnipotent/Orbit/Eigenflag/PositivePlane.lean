import CombUnipotent.Orbit.Eigenflag.Parameter
import CombUnipotent.Orbit.NullComplement

/-! # The positive eigenplane of the fixed-flag pencil -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

variable {s : ℂ} {n : ℕ}

omit [FiniteDimensional ℂ V] in
/-- The eigenvalue equation on the fixed positive flag. -/
theorem positive_pencil (hk : P ≤ ker T) (hh : parameter_direction C P H)
    {u : V} (hu : u ∈ P) (s : ℂ) : (T + s • H) u = s • u := by
  rw [LinearMap.add_apply,LinearMap.smul_apply,hh.2.1 u hu,mem_ker.mp (hk hu),zero_add]

omit [FiniteDimensional ℂ V] in
theorem positive_perp (ht : T ∈ C.g) (hk : P ≤ ker T)
    (hh : parameter_direction C P H) (hs : s ≠ 0)
    {u : V} (hu : (T + s • H) u = s • u) : u ∈ C.B.orthogonal P := by
  rw [BilinForm.mem_orthogonal_iff]
  intro v hv
  have he := C.g.add_mem ht (C.g.smul_mem s hh.1) v u
  rw [positive_pencil hk hh hv,hu,BilinForm.smul_left,BilinForm.smul_right,← two_mul] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left two_ne_zero)).resolve_left hs

omit [FiniteDimensional ℂ V] in
/-- A nonzero eigenvalue cannot occur on the nilpotent middle. -/
theorem positive_plane (ht : T ∈ C.g) (hn : IsNilpotent T) (hk : P ≤ ker T)
    (hh : parameter_direction C P H) (hs : s ≠ 0) :
    Module.End.eigenspace (T + s • H) s = P := by
  refine le_antisymm ?_ (fun _ h ↦ Module.End.mem_eigenspace_iff.mpr (positive_pencil hk hh h s))
  intro u hu
  have he := Module.End.mem_eigenspace_iff.mp hu
  have hp := hh.2.2 _ (positive_perp ht hk hh hs he)
  rw [LinearMap.add_apply,LinearMap.smul_apply] at he
  have hpow (i : ℕ) : s^i • u - (T^i) u ∈ P := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hz := mem_ker.mp (hk ih)
      rw [map_sub,map_smul,sub_eq_zero] at hz
      rw [pow_succ' T,mul_apply_eq_comp,← hz,pow_succ,mul_smul,← smul_sub,
        show s • u - T u = s • H u by rw [← he,add_sub_cancel_left]]
      exact P.smul_mem _ (P.smul_mem _ hp)
  obtain ⟨i,hi⟩ := hn
  simpa only [hi,LinearMap.zero_apply,sub_zero,P.smul_mem_iff (pow_ne_zero i hs)] using hpow i

end BMSZ.Orbit.Eigenflag
