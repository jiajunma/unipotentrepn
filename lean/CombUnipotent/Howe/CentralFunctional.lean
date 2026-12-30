import CombUnipotent.Howe.CentralPieces

/-! # The unique cyclic functional extending a full central character -/

noncomputable section
namespace BMSZ.Theory.CentralTrace
open Paper.JAMS Paper.JAMS.AdjointSpace Paper.JAMS.Family UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
open Counting.Continuation
variable {f : Family} {n : ℕ}

variable (χ : TypeAPacket.Character (f.U n))

def normalized : f.U n →ₗ[ℂ] ℂ := χ.toLinearMap.comp (projection f n)

theorem trace_center (z : Subalgebra.center ℂ (f.U n)) : normalized χ z.val = χ z := by
  change χ (projection f n z.val) = _
  rw [projection_center]

theorem trace_one : normalized χ 1 = 1 := (trace_center χ 1).trans (map_one χ)

theorem cyclic (u v : f.U n) : normalized χ (u*v) = normalized χ (v*u) :=
  congrArg χ (projection_cyclic u v)

theorem trace_mul (z : Subalgebra.center ℂ (f.U n)) (u : f.U n) :
    normalized χ (z.val*u) = χ z * normalized χ u := by
  change χ (projection f n (z.val*u)) = χ z * χ (projection f n u)
  rw [projection_mul,map_mul]

theorem trace_vanishes (I : TwoSidedIdeal (f.U n)) (hi : I ≠ ⊤) (ho : TypeAPacket.Over χ I)
    (u : f.U n) (hu : u ∈ I) : normalized χ u = 0 :=
  character_zero_on_ideal χ I hi ho _ (projection_ideal I hu)

theorem cyclic_projection (L : f.U n →ₗ[ℂ] ℂ) (h : ∀ u v, L (u*v) = L (v*u)) (u : f.U n) :
    L u = L (projection f n u).val := by
  have e : brackets (ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,v,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,h,sub_self]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact e (residual (generators f n) (realize_all (generators f n) generator_realized) u)

theorem unique_trace (L : f.U n →ₗ[ℂ] ℂ) (h : ∀ u v, L (u*v) = L (v*u))
    (hc : ∀ z : Subalgebra.center ℂ (f.U n), L z.val = χ z) : L = normalized χ := by
  ext u
  exact (cyclic_projection L h u).trans (hc _)

theorem finite_trace {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : f.U n →ₐ[ℂ] Module.End ℂ E)
    (hc : ∀ z : Subalgebra.center ℂ (f.U n), ρ z.val = χ z • LinearMap.id) (u : f.U n) :
    LinearMap.trace ℂ E (ρ u) = normalized χ u * Module.finrank ℂ E := by
  have h := cyclic_projection ((LinearMap.trace ℂ E).comp ρ.toLinearMap)
    (by intro x y; simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul]
        exact LinearMap.trace_mul_comm ℂ _ _) u
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,hc,map_smul,LinearMap.trace_id,
    smul_eq_mul] at h
  exact h

end BMSZ.Theory.CentralTrace
