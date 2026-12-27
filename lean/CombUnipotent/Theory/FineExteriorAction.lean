import CombUnipotent.Theory.FineExteriorFrobenius
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # Fine compact types as twisted exterior powers -/

noncomputable section

namespace BMSZ.Theory.FineExterior
open scoped Classical

open Set (powersetCard)
open Set.powersetCard

variable {K I : Type} [Group K] [LinearOrder I] [Fintype I] {d : ℕ}

/-- The product topology on the finite coordinates of the wedge basis. -/
abbrev Coords (I : Type) (d : ℕ) := powersetCard I d → ℂ

/-- Coordinates for the actual exterior power of the standard module. -/
def coordinates (I : Type) [LinearOrder I] [Fintype I] (d : ℕ) :
    (⋀[ℂ]^d (I → ℂ)) ≃ₗ[ℂ] Coords I d :=
  ((Pi.basisFun ℂ I).exteriorPower d).equivFun

/-- A basis column corresponds to a decomposable alternating tensor. -/
theorem coordinates_single (s : powersetCard I d) :
    (coordinates I d).symm (Pi.single s 1) =
      exteriorPower.ιMulti_family ℂ d (Pi.basisFun ℂ I) s := by
  apply (coordinates I d).injective
  rw [LinearEquiv.apply_symm_apply]
  ext t
  simp [coordinates,Module.Basis.equivFun_apply,exteriorPower.basis_repr,Pi.single_apply,Finsupp.single_apply,eq_comm]

variable (ρ : K →* Matrix I I ℂ) (χ : K →* ℂ)

/-- The same twist is used on the type and on the compact Levi.
It need not factor through the matrix group. -/
def twisted (d : ℕ) : Representation ℂ K (Coords I d) where
  toFun k := χ k • ((coordinates I d).toLinearMap.comp
      ((exteriorPower.map d (ρ k).mulVecLin).comp (coordinates I d).symm.toLinearMap))
  map_one' := by
    rw [map_one,map_one,Matrix.mulVecLin_one,exteriorPower.map_id,one_smul]
    apply LinearMap.ext
    intro v
    exact (coordinates I d).apply_symm_apply v
  map_mul' k x := by
    rw [map_mul,map_mul,Matrix.mulVecLin_mul,exteriorPower.map_comp]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.smul_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
      mul_apply_eq_comp,map_smul,LinearEquiv.symm_apply_apply,mul_smul]
    exact smul_comm _ _ _

/-- The compact type is the exterior power pulled back along the
standard projection, with an optional common character twist. -/
def fine (d : ℕ) : Action K where
  V := Coords I d
  act := twisted ρ χ d
  cont k := (twisted ρ χ d k).continuous_of_finiteDimensional

instance fineFinite : FiniteDimensional ℂ (fine ρ χ d).V :=
  inferInstanceAs (FiniteDimensional ℂ (Coords I d))

/-- Matrix coefficients of the twisted type are minors. -/
theorem minor (k : K) (s t : powersetCard I d) :
    twisted ρ χ d k (Pi.single t 1) s =
      χ k * ((ρ k).submatrix (ofFinEmbEquiv.symm s) (ofFinEmbEquiv.symm t)).det := by
  change χ k * (coordinates I d (exteriorPower.map d (ρ k).mulVecLin
    ((coordinates I d).symm (Pi.single t 1))) s) = _
  rw [coordinates_single,exteriorPower.map_apply_ιMulti_family]
  unfold coordinates
  rw [Module.Basis.equivFun_apply,exteriorPower.basis_repr_apply,
    exteriorPower.ιMulti_family,exteriorPower.ιMultiDual_apply_ιMulti]
  congr 1
  rw [← Matrix.det_transpose ((ρ k).submatrix _ _)]
  congr 1
  ext i j
  simp [Module.Basis.coord_apply]

/-- Every vector in a coordinate model expands in the wedge basis. -/
theorem coords_sum (v : Coords I d) :
    ∑ s, v s • Pi.single s (1 : ℂ) = v := by
  simpa [Pi.basisFun_apply] using (Pi.basisFun ℂ (powersetCard I d)).sum_repr v

/-- Continuity of the standard action and the twist imply continuity
of all orbit maps of the twisted exterior power. -/
theorem fine_continuous [TopologicalSpace K] (hρ : Continuous ρ) (hχ : Continuous χ)
    (v : (fine ρ χ d).V) : Continuous (fun k ↦ (fine ρ χ d).act k v) := by
  change Continuous (fun k ↦ twisted ρ χ d k v)
  rw [← coords_sum v]
  simp only [map_sum,map_smul]
  apply continuous_finsetSum
  intro t _
  apply continuous_pi
  intro s
  simp only [Pi.smul_apply,smul_eq_mul,minor]
  refine continuous_const.mul (hχ.mul (Continuous.matrix_det ?_))
  exact continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (ofFinEmbEquiv.symm t j)).comp
      ((continuous_apply (ofFinEmbEquiv.symm s i)).comp hρ)

end BMSZ.Theory.FineExterior
