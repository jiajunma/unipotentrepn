import CombUnipotent.Cartans.RealMatrixSpImage
import CombUnipotent.Cartans.SpWeyl

/-! # The C and M real normalizer is exactly the finite subgroup of the counting proof -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

open Module.End Regular Change
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {N : Subgroup (W ≃ₗ[ℂ] W)}

namespace Chart

theorem empty_one (g : SignedPerm (Fin 0)) : g = 1 :=
  SignedPerm.ext (Equiv.ext (fun i ↦ Fin.elim0 i)) (funext (fun i ↦ Fin.elim0 i))

variable {k : ℕ}

def includeSp (g : CartanSp.Normal (Fin t) A k) : Normalizer t k 0 A :=
  (g.1.1, (permute g.2,1),g.1.2)

theorem normal_sp (g : CartanSp.Normal (Fin t) A k) :
    normalMap t k 0 A (includeSp g) = CartanSp.includeNormal g := rfl

theorem no_flip (w : Normalizer t k 0 A) :
    (∀ x : LinesOf t k 0 A, compactAxis x.1 = true →
      (onLines (normalMap t k 0 A w) x).2 = x.2) ↔
    w.2.1.1 = permute w.2.1.1.π := by
  constructor
  · intro h
    refine SignedPerm.ext rfl (funext fun i ↦ ?_)
    have hi := h (inr (inl (inl i)),false) rfl
    rw [onLines_apply] at hi
    change (if w.2.1.1.ε i = 1 then false else true) = false at hi
    change _ = 1
    simpa using hi
  · intro h
    rintro ⟨i|((j|v)|a),u⟩ hx
    · contradiction
    · rw [onLines_apply]
      change (if w.2.1.1.ε j = 1 then u else !u) = u
      rw [h]
      simp
    · exact v.elim0
    · contradiction

theorem symplectic_image (B : Chart t k 0 A) (hd : B.d = -1) (e : Perm (LinesOf t k 0 A)) :
    Allowed B.data e ↔ ∃! g, onLines (CartanSp.includeNormal g) = e := by
  rw [B.restricted_image e hd]
  constructor
  · rintro ⟨⟨w,rfl,_⟩,hf⟩
    let g : CartanSp.Normal (Fin t) A k := ((w.1,w.2.2),w.2.1.1.π)
    have he : includeSp g = w :=
      Prod.ext rfl (Prod.ext (Prod.ext ((no_flip w).mp hf).symm (empty_one _).symm) rfl)
    have hg : CartanSp.includeNormal g = normalMap t k 0 A w := by rw [← normal_sp,he]
    exact ⟨g,congrArg _ hg,fun x hx ↦
      CartanSp.includeNormal_injective ((onLines_injective hx).trans hg.symm)⟩
  · rintro ⟨g,rfl,_⟩
    rw [← normal_sp]
    refine ⟨⟨_,rfl,fun _ h ↦ normalMap_injective (onLines_injective h)⟩,?_⟩
    exact (no_flip _).mpr rfl
end Chart

end BMSZ.Counting.RealMatrix.Standard
