import CombUnipotent.Cartans.RealMatrixQOrientation
import CombUnipotent.Orbit.RealComponents

/-! # The maximal isotropic subspace of a signed flag in type D* -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.QuaternionOrientation
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Lines Sum Standard
open Orbit.Orientation (top gram anti flag_unit)
variable {n : ℕ}

variable {t k : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)} (p : Standard.Position C H (Chart.quatOrth t k))

open TypeDModel (slots)
open Orbit

variable (q : SignedPerm (X t k))

def first (i : X t k) : V := polar p (onLines q (i,false))

def lagrangian := Submodule.span ℂ (Set.range (first p q))

theorem first_mem (i : X t k) : first p q i ∈ lagrangian p q :=
  Submodule.subset_span (Set.mem_range_self _)

theorem first_eq (o : X t k ≃ Fin n) (i : X t k) :
    first p q i = flag p o q (slots o (i,false)) := by simp [flag,first]

theorem first_independent : LinearIndependent ℂ (first p q) := by
  let o := Fintype.equivFin (X t k)
  obtain ⟨b,hb⟩ := basis p o q
  have h : first p q = b ∘ (fun i ↦ slots o (i,false)) := by
    funext i
    rw [first_eq p q o,← hb]
    rfl
  rw [h]
  exact b.linearIndependent.comp _ (fun i j he ↦ congrArg Prod.fst ((slots o).injective he))

theorem first_orthogonal (i j : X t k) : C.B (first p q i) (first p q j) = 0 := by
  rw [first,first,polar_gram,ite_eq_right]
  rw [← onLines_paired q]
  exact (onLines q).injective.ne (by simp)


theorem lagrangian_dim : finrank ℂ (lagrangian p q) = Fintype.card (X t k) :=
  finrank_span_eq_card (first_independent p q)

theorem full : 2 * finrank ℂ (lagrangian p q) = finrank ℂ V := by
  rw [lagrangian_dim,p.P.map.finrank_eq]
  change _ = finrank ℂ (Y t k → ℂ)
  rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_bool,mul_comm]

theorem lagrangian_null : C.Null (lagrangian p q) := by
  intro x hx y hy
  refine Submodule.span_induction (motive := fun x _ ↦ C.B x y = 0) ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    refine Submodule.span_induction (motive := fun y _ ↦ C.B (first p q i) y = 0)
      ?_ (by simp) ?_ ?_ hy
    · rintro _ ⟨j,rfl⟩
      exact first_orthogonal p q i j
    · intro a b _ _ ha hb
      simp [ha,hb]
    · intro a b _ hb
      simp [hb]
  · intro a b _ _ ha hb
    simp [ha,hb]
  · intro a b _ hb
    simp [hb]

end BMSZ.Counting.RealMatrix.QuaternionOrientation
