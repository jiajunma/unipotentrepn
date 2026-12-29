import CombUnipotent.CountingProof.VolumeProduct
import CombUnipotent.Orbit.IndexTransport

/-! # Matrix groups on the spaces in Counting (6.23)

Take stabilizers of the original structures, including the normalized top
wedge. The linear action on the product is faithful before passing to any
double cover. Its determinant is the product of the two determinants.
-/

noncomputable section

namespace BMSZ.Counting.Standard
open BMSZ.Orbit BMSZ.Analysis BMSZ.TypeA.Induction Module

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {s : Kind} {q : Bool}

/-- Linear changes of coordinates on the two summands. -/
def blockMap (e : (U × W) ≃ₗ[ℂ] V) :
    ((U ≃ₗ[ℂ] U) × (W ≃ₗ[ℂ] W)) →* (V ≃ₗ[ℂ] V) where
  toFun p := autEquiv e (p.1.prodCongr p.2)
  map_one' := (autEquiv e).map_one
  map_mul' x y := (autEquiv e).map_mul (x.1.prodCongr x.2) (y.1.prodCongr y.2)

theorem block_apply (e : (U × W) ≃ₗ[ℂ] V) (g : U ≃ₗ[ℂ] U) (k : W ≃ₗ[ℂ] W) (x : U) (y : W) :
    blockMap e (g, k) (e (x, y)) = e (g x, k y) := aut_apply e (g.prodCongr k) (x, y)

theorem block_injective (e : (U × W) ≃ₗ[ℂ] V) : Function.Injective (blockMap e) := by
  rintro ⟨f, g⟩ ⟨h, k⟩ he
  have hm (x : U) (y : W) : (f x, g y) = (h x, k y) := by
    apply e.injective
    rw [← block_apply, ← block_apply, he]
  exact Prod.ext (LinearEquiv.ext fun x ↦ congrArg Prod.fst (hm x 0))
    (LinearEquiv.ext fun y ↦ congrArg Prod.snd (hm 0 y))

theorem block_det [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (e : (U × W) ≃ₗ[ℂ] V) (g : U ≃ₗ[ℂ] U) (k : W ≃ₗ[ℂ] W) :
    LinearEquiv.det (blockMap e (g, k)) = LinearEquiv.det g * LinearEquiv.det k := by
  refine (LinearEquiv.det_conj (g.prodCongr k) e).trans ?_
  apply Units.ext
  rw [Units.val_mul, LinearEquiv.coe_det, LinearEquiv.coe_prodCongr, LinearMap.det_prodMap,
    LinearEquiv.coe_det, LinearEquiv.coe_det]

def LinearData.group (X : LinearData q V) : Subgroup (V ≃ₗ[ℂ] V) :=
  ClassicalSpace.centralizing X.J

def UnitaryData.group (X : UnitaryData V) : Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {g | Isometry.Preserves X.form X.form g}
  one_mem' := fun _ _ ↦ rfl
  mul_mem' := fun hg hk ↦ Isometry.Preserves.trans hk hg
  inv_mem' := fun hg ↦ Isometry.Preserves.symm hg

variable [FiniteDimensional ℂ V]

theorem Volume.self_iff {A : FormSpace s V} {m : ℕ} (b : Volume A m) (e : V ≃ₗ[ℂ] V) :
    b.Matches b e ↔ LinearEquiv.det e = 1 := by
  rw [b.matches_iff, Orientation.wedge_iff]
  change b.basis.det (e.toLinearMap ∘ b.basis) = 1 ↔ _
  rw [b.basis.det_comp, b.basis.det_self, mul_one, ← Units.val_inj, LinearEquiv.coe_det]
  rfl

namespace ClassicalData

def group (X : ClassicalData s V) : Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {g | g ∈ X.space.realGroup ∧ (orthogonal s → LinearEquiv.det g = 1)}
  one_mem' := ⟨X.space.realGroup.one_mem, fun _ ↦ map_one _⟩
  mul_mem' := by
    intro g k hg hk
    exact ⟨X.space.realGroup.mul_mem hg.1 hk.1, fun h ↦ by rw [map_mul, hg.2 h, hk.2 h, one_mul]⟩
  inv_mem' := by
    intro g hg
    exact ⟨X.space.realGroup.inv_mem hg.1, fun h ↦ by rw [map_inv, hg.2 h, inv_one]⟩

theorem mem_group (X : ClassicalData s V) (g : V ≃ₗ[ℂ] V) :
    g ∈ X.group ↔ X.Preserves X g := by
  constructor
  · rintro ⟨⟨hb, hj⟩, hd⟩
    exact ⟨hb, hj, fun h ↦ ((X.orientation h).2.self_iff g).mpr (hd h)⟩
  · rintro ⟨hb, hj, hv⟩
    exact ⟨⟨hb, hj⟩, fun h ↦ ((X.orientation h).2.self_iff g).mp (hv h)⟩

end ClassicalData

end BMSZ.Counting.Standard
