import CombUnipotent.CrossAction.Recognition

/-! # Character laws for induction, including nonstandard stabilizer coordinates -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H I J V W : Type} [Group G] [Group H] [Group I] [Group J]
  [Finite G] [Finite H] [Finite I] [Finite J]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

variable (φ : H →* G) (ψ : I →* H)

theorem ind_eq_coind (ρ : Representation ℂ H V) :
    (ind φ ρ).character = (coind φ ρ).character := by
  apply char_iff.mpr
  apply Tests.equiv
  intro X
  rw [hom_symm,ind_coind,hom_symm]

theorem ind_char [Fintype H] [Fintype G] (ρ : Representation ℂ H V) (g : G) :
    (ind φ ρ).character g =
      ∑ x, mean (fun h ↦ if φ h * x = x * g then ρ.character h else 0) := by
  rw [ind_eq_coind,coind_char]

theorem trans (ρ : Representation ℂ I V) :
    (ind φ (ind ψ ρ)).character = (ind (φ.comp ψ) ρ).character := by
  apply char_iff.mpr
  apply Tests.equiv
  intro X
  rw [hom_symm,ind_coind,coind_hom,ind_coind,coind_hom,hom_symm _ (ind _ _),
    ind_coind,coind_hom]
  rfl

theorem along_iso (e : H ≃* G) (ρ : Representation ℂ H V) :
    (ind e.toMonoidHom ρ).character = Representation.character (ρ.comp e.symm.toMonoidHom) := by
  apply char_iff.mpr
  apply Tests.equiv
  intro X
  rw [hom_symm,ind_coind,coind_hom,hom_symm _ (ρ.comp _)]
  apply Nat.cast_injective (R := ℂ)
  rw [mean_hom,mean_hom]
  refine mean_equiv e.toEquiv fun x ↦ ?_
  change (realize X).character (e x) * ρ.character x⁻¹ =
    (realize X).character (e x) * ρ.character (e.symm (e x)⁻¹)
  rw [map_inv,e.symm_apply_apply]

theorem transport (ι : I →* G) (ρ : Representation ℂ H V) (σ : Representation ℂ I W)
    (u : H ≃ I) (b : G) (hb : ∀ h, ι (u h) * b = b * φ h)
    (hx : ∀ h, σ.character (u h) = ρ.character h) :
    (ind φ ρ).character = (ind ι σ).character := by
  rw [ind_eq_coind,ind_eq_coind]
  funext g
  simpa only [MonoidHom.one_apply,one_mul] using
    coind_transport φ ι ρ σ u b 1 hb (fun h ↦ by simpa using hx h) g

theorem outer_ind (ι : I →* J) (ρ : Representation ℂ H V) (σ : Representation ℂ I W) :
    (ind (φ.prodMap ι) (outer ρ σ)).character =
      (outer (ind φ ρ) (ind ι σ)).character := by
  funext ⟨x,y⟩
  rw [char_outer,ind_eq_coind,ind_eq_coind,ind_eq_coind,coind_outer_char]

theorem distribute {K : Type} [Fintype K] (ρ : Representation ℂ H V)
    (A : K → FDRep ℂ H) (ha : ∀ h, ρ.character h = ∑ k, (realize (A k)).character h)
    (g : G) : (ind φ ρ).character g = ∑ k, (ind φ (realize (A k))).character g := by
  let := Fintype.ofFinite H
  let := Fintype.ofFinite G
  simp only [ind_char,ha]
  rw [sum_comm (s := (univ : Finset K))]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mean_sum]
  refine congrArg mean (funext fun h ↦ ?_)
  split <;> simp

end BMSZ.Counting.CrossAction
