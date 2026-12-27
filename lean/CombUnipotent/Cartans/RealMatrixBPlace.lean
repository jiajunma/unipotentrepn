import CombUnipotent.Cartans.RealMatrixReadTorus
import CombUnipotent.Cartans.RealMatrixSOOrbits

/-! # Presentations of odd Cartans and their unpaired real axis -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeBModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines Sum
open CartanB.Langlands
open CartanB (realIncl IntegralWeyl)
attribute [local instance] oddDecidable
variable {t s r n : ℕ} {A B G : Type} [DecidableEq A] [Fintype A]
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K : Subgroup (V ≃ₗ[ℂ] V)} {pos : Bool}

abbrev Place (C : ClassicalSpace V) (H : Subgroup (V ≃ₗ[ℂ] V))
    (t s r : ℕ) (A : Type) [Fintype A] (pos : Bool) :=
  Position C H (odd t s r A pos) (augmented t s r A)

open RealTorus (Diagonal)

def coordinate (a : Place C H t s r A pos) : a.Diagonalization (Diagonal t s r A) where
  weight :=
    { toFun z := extend z.val
      map_one' := by funext i; cases i <;> rfl
      map_mul' z w := by
        funext i
        cases i
        · rfl
        · exact (one_mul _).symm }
  injective z w h := Subtype.ext (funext fun i ↦ congrFun h (inl i))
  image := by
    ext u
    exact ⟨fun ⟨z,hz⟩ ↦ ⟨_,z.property,hz.symm⟩,fun ⟨w,hw,he⟩ ↦ ⟨⟨w,hw⟩,he.symm⟩⟩

theorem odd_cardinal (t s r : ℕ) (A : Type) [Fintype A] :
    _root_.Odd (finrank ℂ (Vec (LinesOf t s r A ⊕ Unit))) := by
  rw [finrank_pi,Fintype.card_sum,Fintype.card_unit]
  exact ⟨Fintype.card (Axis t s r A),by simp [LinesOf,Axis,Doubled,mul_comm]⟩

omit [DecidableEq A] in
theorem odd_source [FiniteDimensional ℂ V] (a : Place C H t s r A pos) :
    _root_.Odd (finrank ℂ V) := by
  rw [a.P.map.finrank_eq]
  exact odd_cardinal _ _ _ _

theorem across_iff (g : OddMap t s r A) :
    across g (augmented t s r A) (augmented t s r A) ↔ normalizes (matrixOf g) := by
  rw [← normal_iff]
  constructor
  · intro h
    constructor
    · intro z
      obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := h.2 _ ⟨_,z.property,rfl⟩
      exact ⟨⟨w,hw⟩,fun x ↦ (he x).symm⟩
    · intro w
      obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := h.1 _ ⟨_,w.property,rfl⟩
      exact ⟨⟨z,hz⟩,fun x ↦ (he x).symm⟩
  · intro h
    constructor
    · rintro _ ⟨w,hw,rfl⟩
      obtain ⟨z,he⟩ := h.2 ⟨w,hw⟩
      exact ⟨_,⟨_,z.property,rfl⟩,fun x ↦ (he x).symm⟩
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨w,he⟩ := h.1 ⟨z,hz⟩
      exact ⟨_,⟨_,w.property,rfl⟩,fun x ↦ (he x).symm⟩

end BMSZ.Counting.RealMatrix.TypeBModel
