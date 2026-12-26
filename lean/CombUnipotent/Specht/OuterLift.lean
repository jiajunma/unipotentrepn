import CombUnipotent.Specht.RestrictedTests

/-! # Inducing and restricting a product along the first factor in Corollary 6.15 -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

variable {G H K L V W U Z : Type} [Group G] [Group H] [Group K] [Group L]
  [Finite G] [Finite H] [Finite K] [Finite L]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
  (φ : K →* G) (ψ : L →* H) (A : Representation ℂ K V)

theorem mean_pair (f : K → ℂ) (g : L → ℂ) :
    mean (fun p : K × L ↦ f p.1 * g p.2) = mean f * mean g := by
  let := Fintype.ofFinite K
  let := Fintype.ofFinite L
  rw [mean_eq,mean_eq,mean_eq]
  exact average_prod f g

theorem coind_outer_char (B : Representation ℂ L W) (g : G) (h : H) :
    (coind (φ.prodMap ψ) (outer A B)).character (g,h) =
      (coind φ A).character g * (coind ψ B).character h := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  let := Fintype.ofFinite K
  let := Fintype.ofFinite L
  rw [coind_char,coind_char,coind_char,Fintype.sum_prod_type,sum_mul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [← mean_pair]
  refine congrArg mean (funext ?_)
  rintro ⟨k,l⟩
  have he : (φ.prodMap ψ) (k,l) * (x,y) = (x,y) * (g,h) ↔
      φ k * x = x * g ∧ ψ l * y = y * h := Prod.mk.injEq _ _ _ _ |>.to_iff
  by_cases hp : φ k * x = x * g <;> by_cases hq : ψ l * y = y * h <;>
    simp only [he,hp,hq,char_outer] <;> simp

variable (B : Representation ℂ H W) (C : Representation ℂ K U) (D : Representation ℂ H Z)

def firstLift :=
  let ι := φ.prodMap (MonoidHom.id H)
  finrank ℂ (IntertwiningMap (outer A B) ((ind ι (outer C D)).comp ι))

theorem first_product : firstLift φ A B C D =
    finrank ℂ (C.IntertwiningMap ((coind φ A).comp φ)) * finrank ℂ (D.IntertwiningMap B) := by
  rw [firstLift]
  dsimp only
  rw [reciprocal,ind_coind,coind_hom,← outer_hom]
  refine hom_same_char (U := ↥(coindV φ A) ⊗[ℂ] W) _ _ _ ?_
  funext x
  obtain ⟨k,h⟩ := x
  rw [char_outer]
  change (coind (φ.prodMap (MonoidHom.id H)) (outer A B)).character (φ k,h) = _
  rw [coind_outer_char,show (coind (MonoidHom.id H) B).character h = B.character h from
    single_coset (MonoidHom.id H) Function.bijective_id B h]
  rfl

end BMSZ.Counting.Wreath
