import CombUnipotent.Cartans.RealMatrixQLagrangian

/-! # Transport of the first half of a signed flag by a complex isometry -/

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

open Orbit

theorem move (q : SignedPerm (X t k)) :
    FlagMove C.isometryGroup (lagrangian p 1) (lagrangian p q) (parity q) := by
  let o := Fintype.equivFin (X t k)
  obtain ⟨b,hb⟩ := basis p o 1
  obtain ⟨c,hc⟩ := basis p o q
  let f := b.equiv c (Equiv.refl _)
  have hf (i) : f (b i) = c i := b.equiv_apply i c (Equiv.refl _)
  refine ⟨f,?_,?_,?_⟩
  · have hg : C.B.comp f.toLinearMap f.toLinearMap = C.B := by
      apply LinearMap.BilinForm.ext_basis b
      intro i j
      change C.B (f (b i)) (f (b j)) = C.B (b i) (b j)
      rw [hf,hf,hb,hc]
      exact congrArg (fun M ↦ M i j) ((flag_gram p o q).trans (flag_gram p o 1).symm)
    exact fun x y ↦ congrArg (fun B : LinearMap.BilinForm ℂ V ↦ B x y) hg
  · rw [Orientation.basis_sign,hc,sign,← hb,b.det_self,mul_one]
  · have he : f.toLinearMap ∘ first p 1 = first p q := by
      funext i
      rw [Function.comp_apply,first_eq p 1 o,first_eq p q o,← hb,← hc]
      exact hf _
    rw [lagrangian,Submodule.map_span,← Set.range_comp,he]
    rfl

theorem special_iff [FiniteDimensional ℂ V] (q : SignedPerm (X t k)) :
    SpecialMove C C.isometryGroup (lagrangian p 1) (lagrangian p q) ↔ parity q = 1 := by
  rw [SpecialMove.orthogonal p.he]
  exact ⟨fun h ↦ (move p q).unique h (lagrangian_null p 1) (full p 1),
    fun h ↦ h ▸ move p q⟩

end BMSZ.Counting.RealMatrix.QuaternionOrientation
