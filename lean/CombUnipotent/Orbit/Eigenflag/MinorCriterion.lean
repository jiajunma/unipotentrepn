import CombUnipotent.Orbit.Eigenflag.DualFactor

/-! # Exact criterion for the linearized rank equations -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

open TrivSqZeroExt

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {n : ℕ} {M N : V →ₗ[ℂ] W}

omit [FiniteDimensional ℂ V] in
/-- The first-order rank criterion in both directions. Its
constant term has the tested rank, including rank zero. -/
theorem minor_equations_iff :
    minor_equations M N (finrank ℂ (range M)) ↔ ∀ x, M x = 0 → N x ∈ range M := by
  refine ⟨fun h _ hx ↦ kernel_image h hx,?_⟩
  intro h
  obtain ⟨U,F,hs⟩ := velocity_factor h
  have he : N = (range M).subtype ∘ₗ U + F ∘ₗ M.rangeRestrict := LinearMap.ext hs
  rw [he]
  exact composite_minor (Module.finBasis ℂ (range M)) (range M).subtype F M.rangeRestrict U

end BMSZ.Orbit.Eigenflag
