import CombUnipotent.Cartans.RealMatrixQMove

/-! # Quaternionic reality of the maximal polarization for the pure paired Cartan -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.QuaternionOrientation
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Lines Sum Standard
open Orbit.Orientation (top gram anti flag_unit)
variable {n : ℕ}

variable {t : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)} (p : Standard.Position C H (Chart.quatOrth t 0))

open Orbit

theorem j_first (j : Fin t) :
    C.J (first p 1 (inl (j,false))) = first p 1 (inl (j,true)) := by
  simpa [initial,baseSlot,multiplier,cycle,first] using j_initial p (inl (j,false))

theorem j_second (j : Fin t) :
    C.J (first p 1 (inl (j,true))) = -first p 1 (inl (j,false)) := by
  have h : C.ε * C.d = -1 := by rw [p.he,p.hd]; exact one_mul _
  rw [← j_first,C.J_sq,h,neg_one_smul]

theorem real_flag : Isotropic C (lagrangian p 1) := by
  refine ⟨?_,lagrangian_null p _⟩
  intro x hx
  refine Submodule.span_induction (motive := fun y _ ↦ C.J y ∈ lagrangian p 1)
    ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨⟨j,_|_⟩|((j|j)|j),rfl⟩
    · rw [j_first]
      exact first_mem _ _ _
    · rw [j_second]
      exact Submodule.neg_mem _ (first_mem _ _ _)
    all_goals exact Fin.elim0 j
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro z x _ h
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ h

theorem real_iff [FiniteDimensional ℂ V] (q : SignedPerm (X t 0)) :
    Realized C (lagrangian p q) ↔ parity q = 1 :=
  ((real_flag p).realized_iff (move p q).dim p.hd).trans (special_iff p q)

end BMSZ.Counting.RealMatrix.QuaternionOrientation
