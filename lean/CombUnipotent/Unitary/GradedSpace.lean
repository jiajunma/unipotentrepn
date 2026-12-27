import CombUnipotent.Unitary.GradedConjugacy

/-! # Graded spaces of every signature and transport of projectors -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

open Jordan
variable {C : Sides V} {D : Sides W} {n m : ℕ} {b : Bool} {P : Submodule ℂ V}

def product (V W : Type*) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :
    Sides (V × W) where
  p b := if b then (LinearMap.inl ℂ V W).comp (LinearMap.fst ℂ V W)
    else (LinearMap.inr ℂ V W).comp (LinearMap.snd ℂ V W)
  same b x := by cases b <;> simp
  other b x := by cases b <;> simp
  sum x := by simp

theorem signature_product :
    signature (product V W) = (finrank ℂ V,finrank ℂ W) := by
  have he : range ((product V W).p true) = range (LinearMap.inl ℂ V W) := by
    ext x
    exact ⟨fun ⟨z,hz⟩ ↦ ⟨z.1,hz⟩,fun ⟨z,hz⟩ ↦ ⟨(z,0),hz⟩⟩
  have hf : range ((product V W).p false) = range (LinearMap.inr ℂ V W) := by
    ext x
    exact ⟨fun ⟨z,hz⟩ ↦ ⟨z.2,hz⟩,fun ⟨z,hz⟩ ↦ ⟨(0,z),hz⟩⟩
  rw [signature,he,hf,finrank_range_of_inj (LinearMap.inl_injective),
    finrank_range_of_inj (LinearMap.inr_injective)]

def Sides.pull (D : Sides W) (e : V ≃ₗ[ℂ] W) : Sides V where
  p b := e.symm.toLinearMap.comp ((D.p b).comp e.toLinearMap)
  same b x := by simp [D.same]
  other b x := by simp [D.other]
  sum x := by simp [← map_add,D.sum]

theorem Sides.pull_signature (D : Sides W) (e : V ≃ₗ[ℂ] W) :
    signature (D.pull e) = signature D := by
  have h : Related (D.pull e) D 0 0 :=
    ⟨e,by simp,fun b x ↦ by simp [pull]⟩
  exact congrFun h.ranks_eq 0

abbrev coordinate (z : Signs) := (Fin z.1 → ℂ) × (Fin z.2 → ℂ)

def standard (z : Signs) : Sides (coordinate z) := product _ _

theorem standard_signature (z : Signs) : signature (standard z) = z := by
  simp [standard,signature_product]

theorem exists_sides [FiniteDimensional ℂ V] {z : Signs}
    (h : finrank ℂ V = z.1 + z.2) : ∃ C : Sides V, signature C = z := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) V (coordinate z) (by simp [coordinate,finrank_prod,h])
  exact ⟨(standard z).pull e,((standard z).pull_signature e).trans (standard_signature z)⟩

end BMSZ.TypeA.Induction.Graded
