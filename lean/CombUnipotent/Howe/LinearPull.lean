import CombUnipotent.Analysis.PrincipalWittStrong
import CombUnipotent.Analysis.HeisenbergLines
import CombUnipotent.Analysis.OpenCellCompactOneParamDerivative

/-!
# Linear pullback on the Schwartz space of a finite dimensional real module

The representation is by inverse changes of variables. The weak
derivative follows from pointwise differentiation after transfer to
standard real coordinates.
-/

noncomputable section
namespace BMSZ.Howe.LinearPull
open Analysis Analysis.OpenCell.Compact Analysis.Principal.Model.QMat
open scoped SchwartzMap ContDiff

variable {G E : Type} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : G →* (E →L[ℝ] E))

def change (g : G) : E ≃L[ℝ] E where
  toFun := ρ g⁻¹
  invFun := ρ g
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    change (ρ g * ρ g⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  right_inv x := by
    change (ρ g⁻¹ * ρ g) x = x
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  continuous_toFun := (ρ g⁻¹).continuous
  continuous_invFun := (ρ g).continuous

def pull : G →* (𝓢(E,ℂ) →L[ℂ] 𝓢(E,ℂ)) where
  toFun g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (change ρ g)
  map_one' := by
    ext f x
    change f (ρ (1:G)⁻¹ x) = f x
    rw [inv_one,map_one]
    rfl
  map_mul' g h := by
    ext f x
    change f (ρ (g*h)⁻¹ x) = f (ρ h⁻¹ (ρ g⁻¹ x))
    rw [mul_inv_rev,map_mul]
    rfl

theorem pull_apply (g : G) (f : 𝓢(E,ℂ)) (x : E) :
    pull ρ g f x = f (ρ g⁻¹ x) := rfl

def generator (D : E →L[ℝ] E) (f : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.id ℝ (E →L[ℝ] ℂ))
    D.hasTemperateGrowth (SchwartzMap.fderivCLM ℝ E ℂ f)

theorem generator_apply (D : E →L[ℝ] E) (f : 𝓢(E,ℂ)) (x : E) :
    generator D f x = fderiv ℝ f x (D x) := rfl

variable [FiniteDimensional ℝ E]

theorem scalar_derivative {f d : ℝ → 𝓢(E,ℂ)} (hc : Continuous d)
    (hd : ∀ x t, HasDerivAt (fun s ↦ f s x) (d t x) t)
    (L : 𝓢(E,ℂ) →L[ℂ] ℂ) (t : ℝ) : HasDerivAt (fun s ↦ L (f s)) (L (d t)) t := by
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] Coord n := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let r := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) e.symm
  let i := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) e
  have h (u : 𝓢(E,ℂ)) : i (r u) = u := by
    ext x
    exact congrArg u (e.symm_apply_apply x)
  have ht := Heisenberg.test_of_pointwise (l := n) (f := r ∘ f) (d := r ∘ d)
    (r.continuous.comp hc) (fun x ↦ hd (e.symm x)) (L.comp i) t
  simpa only [ContinuousLinearMap.comp_apply,Function.comp_apply,h] using ht

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem strong (h : Continuous ρ) (f : 𝓢(E,ℂ)) :
    Continuous fun g ↦ pull ρ g f :=
  Pullback.strong (change ρ) f (h.comp continuous_inv) h

end BMSZ.Howe.LinearPull
