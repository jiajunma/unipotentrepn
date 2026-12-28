import CombUnipotent.Theory.SiegelDistributionCoordinates

/-! # Determinants on the left and on the right of a Hom space -/

noncomputable section

namespace BMSZ.Theory.SiegelDistribution
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

variable (X W : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

def post (f : End ℂ W) : End ℂ (X →ₗ[ℂ] W) where
  toFun h := f.comp h
  map_add' _ _ := LinearMap.comp_add _ _ _
  map_smul' _ _ := LinearMap.comp_smul _ _ _

def pre (g : End ℂ X) : End ℂ (X →ₗ[ℂ] W) := g.lcomp ℂ W

theorem det_post (f : End ℂ W) : LinearMap.det (post X W f) =
    LinearMap.det f ^ finrank ℂ X := by
  let b := finBasis ℂ X
  let e : (X →ₗ[ℂ] W) ≃ₗ[ℂ] (Fin (finrank ℂ X) → W) := (b.constr ℂ).symm
  have he : e.toLinearMap.comp ((post X W f).comp e.symm.toLinearMap) =
      LinearMap.pi (fun i ↦ f.comp (LinearMap.proj i)) := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change f ((b.constr ℂ v) (b i)) = f (v i)
    rw [Basis.constr_basis]
  rw [← LinearMap.det_conj _ e,he,LinearMap.det_pi]
  simp

def rows : (X →ₗ[ℂ] W) ≃ₗ[ℂ] (Fin (finrank ℂ W) → Dual ℂ X) :=
  let b := (finBasis ℂ W).equivFun
  { toFun := fun f i ↦ (LinearMap.proj i).comp (b.toLinearMap.comp f)
    invFun := fun t ↦ b.symm.toLinearMap.comp (LinearMap.pi t)
    left_inv := fun f ↦ LinearMap.ext fun x ↦ b.symm_apply_apply (f x)
    right_inv := fun t ↦ funext fun i ↦ LinearMap.ext fun x ↦
      congrFun (b.apply_symm_apply (fun j ↦ t j x)) i
    map_add' := fun r s ↦ funext fun i ↦ LinearMap.ext fun x ↦
      congrFun (b.map_add (r x) (s x)) i
    map_smul' := fun z r ↦ funext fun i ↦ LinearMap.ext fun x ↦
      congrFun (map_smul b z (r x)) i }

theorem det_pre (g : End ℂ X) : LinearMap.det (pre X W g) =
    LinearMap.det g ^ finrank ℂ W := by
  let e := rows X W
  have he : e.toLinearMap.comp ((pre X W g).comp e.symm.toLinearMap) =
      LinearMap.pi (fun i ↦ g.dualMap.comp (LinearMap.proj i)) := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ LinearMap.ext fun x ↦ ?_
    change e (e.symm v) i (g x) = v i (g x)
    rw [LinearEquiv.apply_symm_apply]
  rw [← LinearMap.det_conj _ e,he,LinearMap.det_pi]
  simp [LinearMap.det_dualMap]

end BMSZ.Theory.SiegelDistribution
