import CombUnipotent.Specht.SpechtClassification
import CombUnipotent.CountingProof.WeylReciprocity

/-! # Product groups, external tensors and Frobenius multiplicities -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open OAI.Saxl
variable {G H K L : Type} [Group G] [Group H] [Group K] [Group L]
  {V W V' W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  (ρ : Representation ℂ G V) (σ : Representation ℂ H W)
  (ρ' : Representation ℂ G V') (σ' : Representation ℂ H W')

def outer : Representation ℂ (G × H) (V ⊗[ℂ] W) :=
  tprod (ρ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.snd G H))

def pairChar (χ : G →* ℂ) (ψ : H →* ℂ) : G × H →* ℂ :=
  (χ.comp (MonoidHom.fst G H)) * (ψ.comp (MonoidHom.snd G H))

theorem line_char (χ : G →* ℂ) (g : G) : (characterLine χ).character g = χ g := by
  change LinearMap.trace ℂ ℂ (χ g • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) = _
  rw [map_smul,LinearMap.trace_id,finrank_self,Nat.cast_one,smul_eq_mul,mul_one]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']

theorem char_outer (g : G) (h : H) :
    (outer ρ σ).character (g,h) = ρ.character g * σ.character h := by
  rw [outer,char_tensor]
  rfl

def average (G : Type) [Group G] [Fintype G] (f : G → ℂ) :=
  (Nat.card G : ℂ)⁻¹ * ∑ g, f g

theorem average_prod [Fintype G] [Fintype H] (f : G → ℂ) (g : H → ℂ) :
    average (G × H) (fun p ↦ f p.1 * g p.2) = average G f * average H g := by
  rw [average,average,average,Fintype.sum_prod_type,Nat.card_prod,Nat.cast_mul,
    ← sum_mul_sum,mul_inv_rev]
  ring

theorem hom_avg [Fintype G] :
    (finrank ℂ (ρ.IntertwiningMap ρ') : ℂ) =
      average G (fun g ↦ ρ'.character g * ρ.character g⁻¹) := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (complex_card_ne_zero _)
  exact (card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ').symm

theorem outer_hom [Finite G] [Finite H] :
    finrank ℂ ((outer ρ σ).IntertwiningMap (outer ρ' σ')) =
    finrank ℂ (ρ.IntertwiningMap ρ') * finrank ℂ (σ.IntertwiningMap σ') := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_mul,hom_avg,hom_avg,hom_avg,← average_prod]
  refine congrArg (average _) (funext ?_)
  rintro ⟨g,h⟩
  rw [show (g,h)⁻¹ = (g⁻¹,h⁻¹) from rfl,char_outer,char_outer]
  exact mul_mul_mul_comm _ _ _ _

theorem mult_avg [Fintype K] (φ : K →* G) (χ : K →* ℂ) :
    (inducedMultiplicity φ χ ρ : ℂ) =
      average K (fun k ↦ ρ.character (φ k) * χ k⁻¹) := by
  rw [inducedMultiplicity_eq,← (characterEquiv _ _).finrank_eq,hom_avg]
  simp only [line_char]
  rfl

theorem outer_mult [Finite K] [Finite L] (φ : K →* G) (ψ : L →* H)
    (χ : K →* ℂ) (ξ : L →* ℂ) :
    inducedMultiplicity (φ.prodMap ψ) (pairChar χ ξ) (outer ρ σ) =
      inducedMultiplicity φ χ ρ * inducedMultiplicity ψ ξ σ := by
  let := Fintype.ofFinite K
  let := Fintype.ofFinite L
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_mul,mult_avg,mult_avg,mult_avg,← average_prod]
  refine congrArg (average _) (funext ?_)
  rintro ⟨g,h⟩
  change (outer ρ σ).character (φ g,ψ h) * (χ g⁻¹ * ξ h⁻¹) = _
  rw [char_outer]
  exact mul_mul_mul_comm _ _ _ _

end BMSZ.Counting.Wreath
