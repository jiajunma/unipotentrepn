import CombUnipotent.Cartans.RealMatrixSpGroup

/-! # Actual normalizer action, its exact image and its kernel -/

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

variable [Fintype A] {B : Chart t s r A}

namespace Position
variable (p : Position C H B)

abbrev RealNormalizer (C : ClassicalSpace V) (H : Subgroup (V ≃ₗ[ℂ] V)) :=
  ↥(Standard.normalizer C H)

theorem through_mul (f g : V ≃ₗ[ℂ] V) :
    p.through p (f * g) = p.through p f * p.through p g := by
  apply LinearEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := p.P.map.surjective y
  change _ = p.through p f (p.through p g (p.P.map x))
  rw [through_map,through_map,through_map]
  rfl

def perm (g : RealNormalizer C H) : Perm (LinesOf t s r A) :=
  (p.orbit p ((sends_iff _).mpr g.property)).choose

theorem carries (g : RealNormalizer C H) : Carries (p.through p g.val) (p.perm g) :=
  (p.orbit p ((sends_iff _).mpr g.property)).choose_spec.1

def action : RealNormalizer C H →* Perm (LinesOf t s r A) where
  toFun := p.perm
  map_one' := by
    apply (p.carries 1).unique
    have he : p.through p 1 = 1 := by
      apply LinearEquiv.ext
      intro y
      obtain ⟨x,rfl⟩ := p.P.map.surjective y
      rw [through_map]
      rfl
    rw [show (1 : RealNormalizer C H).val = 1 from rfl,he]
    exact Carries.refl _
  map_mul' g h := by
    apply (p.carries (g*h)).unique
    rw [Subgroup.coe_mul,p.through_mul]
    exact (p.carries g).mul (p.carries h)

theorem range (e : Perm (LinesOf t s r A)) :
    e ∈ p.action.range ↔ Allowed B.data e := by
  rw [← p.normalizer p]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g.val,(sends_iff _).mpr g.property,p.carries _⟩
  · rintro ⟨f,hf,hc⟩
    exact ⟨⟨f,(sends_iff _).mp hf⟩,(p.carries _).unique hc⟩

end Position

end BMSZ.Counting.RealMatrix.Standard
