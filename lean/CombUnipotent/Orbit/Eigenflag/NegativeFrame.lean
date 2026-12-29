import CombUnipotent.Orbit.Eigenflag.PlaneLimit

/-! # The regular negative frame and its specialization -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

variable {s : ℂ} {n : ℕ}

open Zariski
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

open Filter (cofinite eventually_cofinite_ne)
variable {f : ℂ → W →ₗ[ℂ] V}

/-- A single polynomial operator gives eigenvectors specializing
to every vector in the candidate negative plane. -/
theorem negative_section (T H : Module.End ℂ V) :
    ∃ f : ℂ → negative_limit T H →ₗ[ℂ] V,
      polynomial_family f ∧ f 0 = (negative_limit T H).subtype ∧
      ∀ (s : ℂ) u, (T + s • (H+1)) (f s u) = 0 := by
  obtain ⟨n,he,_⟩ := stabilized T H
  obtain ⟨f,hf,h₀,ht⟩ := polynomial_tail T H n
  have hi : negative_limit T H ≤ tails T H n := he ▸ inf_le_right
  let r := Submodule.inclusion hi
  refine ⟨fun s ↦ f s ∘ₗ r,fun w l ↦ hf (r w) l,?_,?_⟩
  · change f 0 ∘ₗ r = _
    rw [h₀]
    rfl
  · intro s u
    rw [comp_apply,ht]
    exact mem_ker.mp u.prop.1

omit [FiniteDimensional ℂ V] in
theorem negative_shift (T H : Module.End ℂ V) (s : ℂ) :
    ker (T + s • (H+1)) = Module.End.eigenspace (T + s • H) (-s) := by
  ext u
  rw [mem_ker,Module.End.mem_eigenspace_iff,smul_add,← add_assoc,LinearMap.add_apply,
    LinearMap.smul_apply,one_apply_eq_self,neg_smul,eq_neg_iff_add_eq_zero]

/-- A polynomial family of plane isomorphisms exists on an open
neighbourhood of zero. The image for nonzero parameters in it
is the entire negative eigenspace. -/
theorem negative_frame (ht : T ∈ C.g) (hn : IsNilpotent T) (hk : P ≤ ker T)
    (hh : parameter_direction C P H) :
    PlaneLimit (fun s : ℂ ↦ Module.End.eigenspace (T + s • H) (-s)) (negative_limit T H) := by
  obtain ⟨f,hf,h₀,he⟩ := negative_section T H
  refine ⟨f,hf,h₀,?_⟩
  filter_upwards [eventually_cofinite_ne (0:ℂ),generic_rank hf] with s hs hr
  rw [← negative_shift]
  rw [h₀,Submodule.range_subtype,limit_dimension ht hk hh] at hr
  refine Submodule.eq_of_le_of_finrank_le ?_ ((negative_dimension ht hk hh hn hs).le.trans hr)
  rintro _ ⟨u,rfl⟩
  exact mem_ker.mpr (he s u)

end BMSZ.Orbit.Eigenflag
