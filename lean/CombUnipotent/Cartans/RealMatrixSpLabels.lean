import CombUnipotent.Cartans.RealMatrixSpDelta

/-! # Equivariance of labelled weight lines on the original classical space -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Lines Regular
variable {t s r : ℕ} {A : Type} [Fintype A] {B : Chart t s r A}
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H H' : Subgroup (V ≃ₗ[ℂ] V)} (p : Standard.Position C H B) (q : Standard.Position C H' B)
  {f : V ≃ₗ[ℂ] V} (x y : SignedPerm (Axes t s r A))

def vector (i : LinesOf t s r A) : V := p.P.map.symm (letter (onLines x i))

theorem vector_eq (i : LinesOf t s r A) :
    p.P.map (vector p x i) = letter (onLines x i) := p.P.map.apply_symm_apply _

def sameLines (f : V ≃ₗ[ℂ] V) :=
  ∀ i, ∃ c : ℂ, c ≠ 0 ∧ f (vector p x i) = c • vector q y i

theorem lines_iff {e : Perm (LinesOf t s r A)} (h : Carries (p.through q f) e) :
    sameLines p q x y f ↔ onLines y = e * onLines x := by
  obtain ⟨c,hc⟩ := h
  have hv (i : LinesOf t s r A) :
      q.P.map (f (vector p x i)) = c (onLines x i) • letter (e (onLines x i)) := by
    rw [← p.through_map q,vector_eq]
    exact (hc _).2
  constructor
  · intro hl
    apply Equiv.ext
    intro i
    obtain ⟨u,hu,hm⟩ := hl i
    have he := hv i
    rw [hm,map_smul,vector_eq] at he
    change onLines y i = e (onLines x i)
    by_contra hn
    exact hu (by simpa [letter_apply,hn] using congrFun he (onLines y i))
  · intro he i
    refine ⟨_,(hc (onLines x i)).1,q.P.map.injective ?_⟩
    rw [hv,map_smul,vector_eq,he]
    rfl

end BMSZ.Counting.RealMatrix.Standard
