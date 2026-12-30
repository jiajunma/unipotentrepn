import CombUnipotent.Orbit.Eigenflag.LevelForm
import CombUnipotent.Orbit.Eigenflag.Parameter
import CombUnipotent.Orbit.Eigenflag.VariationForm

/-! # The parameter direction paired with lifts of the gap planes -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {k j : ℕ} {Q : Submodule ℂ V}
  {H F : Module.End ℂ V} {x y : V}

omit [FiniteDimensional ℂ V] in
/-- The gap condition places each lift in the orthogonal
complement of its plane. -/
theorem gap_perp (ht : T ∈ C.g) (h : PairSpace C T j P)
    (hx : (T^j) x ∈ P) : x ∈ C.B.orthogonal P := by
  intro v hv
  obtain ⟨u,_,rfl⟩ := h.lift hv
  exact gap_iso ht h hv hx

omit [FiniteDimensional ℂ V] in
theorem parameter_power (ht : T ∈ C.g) (hk : P ≤ ker T)
    (hh : parameter_direction C P H) (hx : (T^j) x ∈ P)
    (hx' : x ∈ C.B.orthogonal P) :
    power_variation T H (j+1) x = (T^j) x := by
  induction j generalizing x with
  | zero =>
    simp only [pow_zero,one_apply_eq_self] at hx
    simp [power_variation,hh.2.1 x hx]
  | succ j ih =>
    have hp (u : V) (hu : u ∈ P) : T u ∈ P := by
      rw [mem_ker.mp (hk hu)]
      exact P.zero_mem
    rw [pow_succ,mul_apply_eq_comp] at hx
    rw [variation_right,LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,
      ih hx (stable_perp ht hp x hx'),pow_succ,mul_apply_eq_comp,mul_apply_eq_comp,
      mem_ker.mp (hk (hh.2.2 x hx')),map_zero,add_zero]

omit [FiniteDimensional ℂ V] in
/-- The two ways of imposing the parameter direction give
opposite pairings on lifts from opposite planes. -/
theorem parameter_pairing (ht : T ∈ C.g) (hP : PairSpace C T j P)
    (hQ : PairSpace C T j Q) (hx : (T^j) x ∈ P) (hy : (T^j) y ∈ Q)
    (hh : parameter_direction C P H) (hf : parameter_direction C Q F) :
    C.B (power_variation T H (j+1) x) y = gap_form C T j x y ∧
    C.B (power_variation T F (j+1) x) y = -gap_form C T j x y := by
  constructor
  · rw [parameter_power ht hP.killed hh hx (gap_perp ht hP hx)]
    rfl
  · rw [variation_adjoint ht hf.1,parameter_power ht hQ.killed hf hy (gap_perp ht hQ hy)]
    change _ = -C.B ((T^j) x) y
    rw [skew_pow ht,pow_succ]
    ring

end BMSZ.Orbit.Eigenflag
