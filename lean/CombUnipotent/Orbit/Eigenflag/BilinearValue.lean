import CombUnipotent.Orbit.Eigenflag.VectorValue
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Bilinear polynomial functions and the product rule at dual points -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {σ : Type*} {E V W U : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {S : Set E} {a : σ → TrivSqZeroExt ℂ ℂ}
  {f g : E → ℂ} {t u : TrivSqZeroExt ℂ ℂ}

variable {F : E → V} {G : E → W} {x : V} {y : W}

theorem vector_value.smul {s : ℂ} (h : vector_value e a f s)
    (k : vector_value e a F x) :
    vector_value e a (fun b ↦ f b • F b) (s • F 0 + f 0 • x) := by
  intro l
  have h₁ := h LinearMap.id
  have ht := (h₁.mul (k l))
  simp only [LinearMap.id_apply] at ht
  simp only [map_add,map_smul,smul_eq_mul]
  refine Eq.mpr (congrArg (dual_value e a _) ?_) ht
  apply TrivSqZeroExt.ext
  · rfl
  · change s * l (F 0) + f 0 * l x = f 0 * l x + s * l (F 0)
    exact add_comm _ _

theorem vector_value.sum {ι : Type*} [Fintype ι] {L : ι → E → V} {d : ι → V}
    (h : ∀ i, vector_value e a (L i) (d i)) :
    vector_value e a (fun b ↦ ∑ i, L i b) (∑ i, d i) := by
  intro l
  have hs := dual_value.sum (fun i ↦ h i l)
  simp only [map_sum]
  refine Eq.mpr (congrArg (dual_value e a _) ?_) hs
  apply TrivSqZeroExt.ext
  · exact (TrivSqZeroExt.fst_sum Finset.univ
      (fun i ↦ ((l (L i 0),l (d i)) : TrivSqZeroExt ℂ ℂ))).symm
  · exact (TrivSqZeroExt.snd_sum Finset.univ
      (fun i ↦ ((l (L i 0),l (d i)) : TrivSqZeroExt ℂ ℂ))).symm

/-- Product rule with both the ordinary value and its
first variation computed by the same polynomial. -/
theorem vector_value.bilinear [FiniteDimensional ℂ V]
    (h : vector_value e a F x) (k : vector_value e a G y) (B : V →ₗ[ℂ] W →ₗ[ℂ] U) :
    vector_value e a (fun b ↦ B (F b) (G b)) (B x (G 0) + B (F 0) y) := by
  let d := Module.finBasis ℂ V
  have he (v : V) (w : W) : (∑ i, d.coord i v • B (d i) w) = B v w := by
    have hu := congrArg (fun z ↦ B z w) (d.sum_repr v)
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Basis.coord_apply] using hu
  have hs := vector_value.sum fun i ↦ (h.map (d.coord i)).smul (k.map (B (d i)))
  simpa only [Finset.sum_add_distrib,he] using hs

end BMSZ.Orbit.Eigenflag
