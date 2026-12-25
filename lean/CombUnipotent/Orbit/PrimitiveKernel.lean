import CombUnipotent.Orbit.JordanHeads

/-! # Nilpotence in the kernel of the action on primitive quotients -/

noncomputable section

namespace BMSZ.Orbit.Jordan
open Module LinearMap HalfFlag

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {T N : Module.End ℂ V}
  {m n : ℕ} {H : ℕ → Submodule ℂ V}

theorem stable_kernel (hc : ∀ x, T (N x) = N (T x)) {x : V} (hx : x ∈ ker (T^n)) :
    N x ∈ ker (T^n) := by
  rw [mem_ker,intertwine_pow (f := N) hc,mem_ker.mp hx,map_zero]

theorem stable_lower (hc : ∀ x, T (N x) = N (T x)) {x : V} (hx : x ∈ lower T n) :
    N x ∈ lower T n := by
  rw [lower_eq] at hx ⊢
  refine ⟨stable_kernel hc hx.1,?_⟩
  obtain ⟨u,hu,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx.2
  rw [map_add,← hc]
  exact Submodule.add_mem_sup (stable_kernel hc hu) ⟨_,rfl⟩

/-- A trivial action on the primitive quotients lowers the kernel
filtration by one step modulo the image of T. -/
theorem filtration (hh : ∀ i, Head T i (H i)) (hc : ∀ x, T (N x) = N (T x))
    (hb : ∀ i, ∀ x ∈ H i, N x ∈ lower T i) (n : ℕ) {x : V} (hx : x ∈ ker (T^(n+1))) :
    N x ∈ ker (T^n) ⊔ range T := by
  have he : N x ∈ lower T n := by
    rw [← (hh n).cover] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem _ (stable_lower hc hu) (hb _ _ hv)
  rw [lower_eq] at he
  exact he.2

theorem range_after (hh : ∀ i, Head T i (H i)) (hc : ∀ x, T (N x) = N (T x))
    (hb : ∀ i, ∀ x ∈ H i, N x ∈ lower T i) (n : ℕ) {x : V} (hx : x ∈ ker (T^n)) :
    (N^n) x ∈ range T := by
  induction n generalizing x with
  | zero =>
    have hz : x = 0 := mem_ker.mp hx
    rw [hz,map_zero]; exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨u,hu,_,⟨v,rfl⟩,he⟩ := Submodule.mem_sup.mp (filtration hh hc hb n hx)
    rw [pow_succ,Module.End.mul_eq_comp,comp_apply,← he,map_add,
      intertwine_pow (f := T) (fun x ↦ (hc x).symm)]
    exact Submodule.add_mem _ (ih hu) ⟨_,rfl⟩

/-- If T has nilpotence exponent m, the kernel acts nilpotently
with the uniform exponent m², including the zero space. -/
theorem nilpotent_kernel (hh : ∀ i, Head T i (H i)) (ht : T^m = 0)
    (hc : ∀ x, T (N x) = N (T x)) (hb : ∀ i, ∀ x ∈ H i, N x ∈ lower T i) :
    N^(m*m) = 0 := by
  have he (x : V) : (N^m) x ∈ range T := range_after hh hc hb m (by rw [ht,ker_zero]; trivial)
  have hc' (x : V) : T ((N^m) x) = (N^m) (T x) :=
    (intertwine_pow (f := T) (fun x ↦ (hc x).symm) m x).symm
  ext x
  have hu (i : ℕ) : (N^(m*i)) x ∈ range (T^i) := by
    induction i with
    | zero => exact ⟨x,by simp⟩
    | succ i ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨z,hz⟩ := he y
      refine ⟨z,?_⟩
      rw [Nat.mul_succ,add_comm (m*i),pow_add N,pow_succ T,Module.End.mul_eq_comp,comp_apply,
        hz,intertwine_pow (f := N^m) hc',hy,Module.End.mul_eq_comp,comp_apply]
  have hz := hu m
  rw [ht,range_zero] at hz
  exact hz

end BMSZ.Orbit.Jordan
