import CombUnipotent.Annihilator.CentralCharacter

/-! # Central coordinates extended by Lie characters -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.LieData
open Module LieAlgebra LieModule
open scoped Classical

variable (D : LieData)

abbrev centralSpace : Submodule ℂ D.L := (center ℂ D.L).toSubmodule

/-- The Killing form is zero when one input is central. -/
theorem killing_central (x z : D.L) (hz : z ∈ center ℂ D.L) :
    killingForm ℂ D.L x z = 0 := by
  rw [killingForm_apply_apply,D.central_ad z hz,LinearMap.comp_zero,map_zero]

theorem central_coordinates (h : D.Reductive) {ι : Type} (e : Basis ι ℂ D.centralSpace) :
    ∃ f : ι → Dual ℂ D.L, (∀ i (x y : D.L), f i ⁅x,y⁆ = 0) ∧
      ∀ i (z : D.centralSpace), f i z.val = e.coord i z := by
  obtain ⟨p,hp⟩ := D.centralSpace.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr D.centralSpace.injective_subtype)
  choose f hc hf using fun i ↦ D.extends_centre h ((e.coord i).comp p)
  exact ⟨f,hc,fun i z ↦ (hf i z.val z.prop).trans
    (congrArg (e.coord i) (show p z.val = z from DFunLike.congr_fun hp z))⟩

variable {D} {ι : Type} [Fintype ι] (f : ι → Dual ℂ D.L)

/-- Add a symmetric form on the central coordinates to the Killing form. -/
def correctedForm : D.L →ₗ[ℂ] Dual ℂ D.L :=
  killingForm ℂ D.L + ∑ i, (f i).smulRight (f i)

theorem corrected_apply (x y : D.L) :
    correctedForm (D := D) f x y = killingForm ℂ D.L x y + ∑ i, f i x * f i y := by
  simp only [correctedForm,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.smul_apply,smul_eq_mul]

theorem corrected_basis (e : Basis ι ℂ D.centralSpace)
    (he : ∀ i (z : D.centralSpace), f i z.val = e.coord i z) (x : D.L) (j : ι) :
    correctedForm (D := D) f x (e j).val = f j x := by
  rw [corrected_apply,D.killing_central _ _ (e j).prop,zero_add]
  simp [he,Basis.coord_apply,Finsupp.single_apply]

theorem corrected_zero (e : Basis ι ℂ D.centralSpace)
    (he : ∀ i (z : D.centralSpace), f i z.val = e.coord i z) (x : D.L)
    (hx : x ∈ center ℂ D.L)
    (hz : ∀ z ∈ center ℂ D.L, correctedForm (D := D) f x z = 0) : x = 0 := by
  let v : D.centralSpace := ⟨x,hx⟩
  have hv : v = 0 := by
    apply e.repr.injective
    ext i
    rw [map_zero]
    change e.repr v i = 0
    change e.coord i v = 0
    rw [← he,← corrected_basis f e he]
    exact hz _ (e i).prop
  exact congrArg Subtype.val hv

end BMSZ.Counting.Continuation.AV.LieData
