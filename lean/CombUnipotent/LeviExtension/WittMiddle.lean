import CombUnipotent.LeviExtension.WittCartan

/-! # The source Lie algebra in the middle block -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

theorem middle_diagonal (y : End ℂ (middle Q E)) (x : Blocks Q E) :
    hE.diagonal 0 y (hE.coordinates x) = hE.coordinates (0,y x.2.1,0) := by
  have h (w : opposite Q E) : hE.partnerEnd 0 w = 0 := by
    apply hE.dualPartner.injective
    rw [map_zero]
    ext u
    change pair Q E u (hE.partnerEnd 0 w) = 0
    rw [partner_end]
    simp
  rw [diagonal_apply,h]
  rfl

/-- Extend a middle endomorphism by zero on the two isotropic blocks. -/
def middleLift : End ℂ (middle Q E) →ₗ[ℂ] End ℂ V where
  toFun := hE.diagonal 0
  map_add' y z := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := hE.coordinates.surjective x
    rw [LinearMap.add_apply,middle_diagonal,middle_diagonal,middle_diagonal,← map_add]
    simp
  map_smul' c y := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := hE.coordinates.surjective x
    change hE.diagonal 0 (c • y) _ = c • hE.diagonal 0 y _
    rw [middle_diagonal,middle_diagonal,← map_smul]
    simp

variable (y : End ℂ (middle Q E))

theorem middle_blocks (x : Blocks Q E) :
    middleLift hE y (hE.coordinates x) = hE.coordinates (0,y x.2.1,0) :=
  middle_diagonal hE y x

theorem middle_left {x : V} (hx : x ∈ E) : middleLift hE y x = 0 :=
  hE.diagonal_left 0 y ⟨x,hx⟩

theorem middle_right {x : V} (hx : x ∈ opposite Q E) : middleLift hE y x = 0 := by
  simpa [coordinates_apply] using middle_blocks hE y (0,0,⟨x,hx⟩)

theorem middle_apply (x : middle Q E) : middleLift hE y x = y x :=
  hE.diagonal_middle 0 y x

theorem middle_injective : Function.Injective (middleLift hE) := by
  intro y z he
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [← middle_apply hE y,he,middle_apply]

theorem middle_cartan (hy : y ∈ hE.adapted.space.p) : middleLift hE y ∈ Q.p := by
  refine ⟨hE.diagonal_skew 0 hy.1,fun x ↦ ?_⟩
  obtain ⟨⟨u,v,w⟩,rfl⟩ := hE.coordinates.surjective x
  have hu : Q.S u ∈ opposite Q E := (opposite Q E).smul_mem _ ⟨u,u.prop,rfl⟩
  have hw : Q.S w ∈ E := by
    rw [Q.S_apply]
    apply E.smul_mem
    obtain ⟨z,hz,e⟩ := w.prop
    rw [← e,Q.L_sq]
    exact E.smul_mem _ hz
  simp only [coordinates_apply,map_add,middle_left hE y u.prop,
    middle_right hE y w.prop,middle_right hE y hu,middle_left hE y hw,
    zero_add,add_zero,middle_apply]
  change Q.S (y v) = -(middleLift hE y ((hE.adapted.space.S v).val))
  rw [middle_apply]
  exact congrArg Subtype.val (hy.2 v)

end BMSZ.Theory.LeviExtension.CompactBase
