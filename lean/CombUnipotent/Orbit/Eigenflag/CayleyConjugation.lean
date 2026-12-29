import CombUnipotent.Orbit.Eigenflag.CayleyVariation

/-! # A regular isometric motion and its conjugation differential -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {D A H L : Module.End ℂ V} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {σ : Type*} {e : E ≃ₗ[ℂ] (σ → ℂ)} {a : σ → TrivSqZeroExt ℂ ℂ}

theorem motion_regular [Finite σ] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (d : E →ₗ[ℂ] Module.End ℂ V) : regular_vector e (motion d) :=
  (motion_variation e d (local_point.zero σ) (fun _ ↦ rfl)).regular

/-- The denominator stays invertible on a principal open.
There the Cayley formula gives genuine isometries. -/
theorem motion_isometric [Finite σ] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {d : E →ₗ[ℂ] Module.End ℂ V} (hd : ∀ y, d y ∈ C.g) :
    near_zero e (fun y ↦ IsUnit (motion d y) ∧
      ∀ v w, C.B (motion d y v) (motion d y w) = C.B v w) := by
  have hu := (variation.const e 0 (1 : Module.End ℂ V)).sub
    (variation.linear (a := 0) e (fun _ ↦ rfl) ((2:ℂ)⁻¹ • d))
  have hv := hu.regular.unit_near (by rw [map_zero,sub_zero]; exact isUnit_one)
  refine hv.mono (fun y hy ↦ ?_)
  have hdy := C.g.smul_mem ((2:ℂ)⁻¹) (hd y)
  exact ⟨cayley_unit hdy hy,cayley_form hdy hy⟩

/-- Conjugation written as a regular expression on the open
where the frame is invertible. -/
def conjugated (A L : Module.End ℂ V) := A * L * Ring.inverse A

omit [FiniteDimensional ℂ V] in
theorem conjugated_equiv (h : IsUnit A) (L : Module.End ℂ V) :
    conjugated A L = (unit_equiv h).conj L := rfl

theorem variation.conjugated {M N : E → Module.End ℂ V}
    (h : variation e a M D) (k : variation e a N A)
    (h₀ : M 0 = 1) (hx : local_point a) (ha : ∀ i, (a i).fst = 0) :
    variation e a (fun y ↦ conjugated (M y) (N y)) (⁅D,N 0⁆ + A) := by
  have hv := (h.mul k).mul (inverse_variation h h₀ hx ha)
  rw [h₀,Ring.inverse_one,mul_one,one_mul,one_mul,mul_neg] at hv
  change variation e a _ (D * N 0 - N 0 * D + A)
  rw [show D * N 0 - N 0 * D + A = D * N 0 + A + -(N 0 * D) by abel]
  exact hv

end BMSZ.Orbit.Eigenflag
