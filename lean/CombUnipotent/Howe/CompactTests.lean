import CombUnipotent.Analysis.ThetaSaturation

/-!
# Finite compact tests

No topology or continuity hypothesis is put on the test. The space
of all intertwining maps is finite-dimensional exactly when their
images admit a common finite-dimensional bound.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.SectionTen.HarishChandra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] {r : G →* Module.End ℂ X}

def compactMaps (τ : G →* Module.End ℂ Y) (r : G →* Module.End ℂ X) :
    Submodule ℂ (Y →ₗ[ℂ] X) where
  carrier := {f | ∀ k y, f (τ k y) = r k (f y)}
  add_mem' := by
    intro f g hf hg k y
    rw [LinearMap.add_apply,LinearMap.add_apply,hf,hg,map_add]
  zero_mem' := by intro k y; simp
  smul_mem' := by
    intro c f hf k y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,hf,map_smul]

theorem compactMaps_finite_iff [FiniteDimensional ℂ Y] (τ : G →* Module.End ℂ Y) :
    FiniteDimensional ℂ (compactMaps τ r) ↔
    ∃ U : Submodule ℂ X, FiniteDimensional ℂ U ∧
      ∀ f : Y →ₗ[ℂ] X, (∀ k y, f (τ k y) = r k (f y)) → ∀ y, f y ∈ U := by
  constructor
  · intro h
    let S := compactMaps τ r
    let b := finBasis ℂ S
    let U := ⨆ i, LinearMap.range (b i).val
    have hu : U.FG := Submodule.fg_iSup (fun i ↦ LinearMap.range (b i).val)
      fun _ ↦ Module.Finite.iff_fg.mp inferInstance
    refine ⟨U,Module.Finite.of_fg hu,fun f hf y ↦ ?_⟩
    let u : S := ⟨f,hf⟩
    let a := (LinearMap.applyₗ (R := ℂ) y).comp S.subtype
    change a u ∈ U
    rw [← b.sum_repr u,map_sum]
    refine U.sum_mem fun i _ ↦ ?_
    rw [map_smul]
    exact U.smul_mem _ ((le_iSup (fun j ↦ LinearMap.range (b j).val) i) ⟨y,rfl⟩)
  · rintro ⟨S,_,h⟩
    have := maps_finite (V := Y) S
    exact Submodule.finiteDimensional_of_le (S₂ := maps Y S)
      (fun f hf ↦ mem_maps.mpr (h f hf))

theorem finiteTypes_iff : FiniteTypes r ↔
    ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
      (τ : G →* Module.End ℂ Y), FiniteDimensional ℂ (compactMaps τ r) :=
  ⟨fun h _ _ _ _ τ ↦ (compactMaps_finite_iff τ).mpr (h τ),
   fun h _ _ _ _ τ ↦ (compactMaps_finite_iff τ).mp (h τ)⟩

end BMSZ.AC
