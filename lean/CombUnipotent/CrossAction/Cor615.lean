import CombUnipotent.CrossAction.Ambient

/-! # Corollary 6.15 by induction in stages for the cross-action orbits -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H I J V W : Type} [Group G] [Group H] [Group I] [Group J]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
open Cartans
variable {B : OrbitTable I} {P : OrbitTable J} {T : OrbitTable G}

/-- A bijection of the orbit sets with the stabilizer and sign data. -/
structure Layout (B : OrbitTable I) (P : OrbitTable J) (T : OrbitTable G)
    (φ : B.ambient × P.ambient →* T.ambient) where
  orbits : B.C × P.C ≃ T.C
  chars (a : B.C) (b : P.C) : At (B := B) (P := P) (T := T) φ a b (orbits (a,b))

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
  {ρ : Representation ℂ B.ambient V} {σ : Representation ℂ P.ambient W}
  {τ : Representation ℂ T.ambient X}

theorem cor_6_15 {φ : B.ambient × P.ambient →* T.ambient} (D : Layout B P T φ)
    (hb : Standard B ρ) (hp : Standard P σ) (ht : Standard T τ) :
    Nonempty (τ.Equiv (ind φ (outer ρ σ))) := by
  apply char_iff.mp
  funext g
  rw [ht,distribute φ _ _ (hb.product hp),← Equiv.sum_comp D.orbits]
  refine sum_congr rfl ?_
  rintro ⟨a,b⟩ _
  exact congrFun (D.chars a b).character.symm g

theorem cor_6_15_product {e : B.ambient × P.ambient ≃* T.ambient}
    (D : Layout B P T e.toMonoidHom)
    (hb : Standard B ρ) (hp : Standard P σ) (ht : Standard T τ) :
    Nonempty ((outer ρ σ).Equiv (τ.comp e.toMonoidHom)) := by
  apply char_iff.mp
  have he := char_iff.mpr (cor_6_15 D hb hp ht)
  rw [along_iso] at he
  funext g
  change (outer ρ σ).character g = τ.character (e g)
  rw [he]
  change _ = (outer ρ σ).character (e.symm (e g))
  rw [e.symm_apply_apply]

end BMSZ.Counting.CrossAction
