import CombUnipotent.Analysis.CartanTangentExp

/-!
# From a real Lie frame to the Haar formula

The assumptions now involve only algebraic frame relations and
membership of ordinary matrix exponentials.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Tangent
open RootDensity Matrix Set

variable {R : Signature} {m : ℕ} {G B : Type*} [Group G] [TopologicalSpace G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B] {K : Subgroup G}

namespace Frame
open NormedSpace MeasureTheory ClassicalSpace

variable (T : Frame R m K B) {a : Coord R.rank → G}

def IsAxis (a : Coord R.rank → G) : Prop :=
  (∀ t u, a (t + u) = a t * a u) ∧ ∀ t, T.ρ (a t) = exp (T.Φ (axis R m t))

theorem radial_of_exp (ha : T.IsAxis a) (hs : T.Scales a) : T.Radial a := by
  let d := LinearMap.toContinuousLinearMap (T.Φ.comp (axis R m))
  have he : T.ρ ∘ a = exp ∘ d := funext ha.2
  have hsm : ContDiff ℝ 1 (T.ρ ∘ a) := he.symm ▸ smooth_exp.comp d.contDiff
  refine ⟨hsm,?_,hs.shift⟩
  intro t v
  have hd : HasFDerivAt exp (1 : B →L[ℝ] B) (d 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  have h₀ : HasFDerivAt (T.ρ ∘ a) d 0 := by
    rw [he]
    exact hd.comp 0 d.hasFDerivAt
  have h₁ := (hsm.differentiable one_ne_zero (t+0)).hasFDerivAt.comp 0
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : Coord R.rank)).const_add t)
  have h₂ := h₀.const_mul (T.ρ (a t))
  have h : (fun u ↦ T.ρ (a t) * (T.ρ ∘ a) u) = (T.ρ ∘ a) ∘ (fun u ↦ t + id u) := by
    funext u
    simp [ha.1]
  rw [h] at h₂
  have h' := DFunLike.congr_fun (h₁.unique h₂) v
  rw [add_zero] at h'
  exact h'

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {H : Seed C R} {M : C.MatrixModel G}
  [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

def formula (F : Frame R m M.compact B) (he : F.Exponentiates)
    (ha : F.IsAxis (H.radial M)) (hs : F.Scales (H.radial M))
    (hf : R.Fits C) (hn : M.Native) (dg : Measure G) [dg.IsHaarMeasure] :
    Symplectic.Formula R (M.coord R hf) dg := by
  have : CompactSpace M.compact := isCompact_iff_compactSpace.mp (hn.compact R hf)
  exact haar (F.arc he _ (left_compact R m)) (F.arc he _ (right_compact R m))
    (F.radial_of_exp ha hs) hf hn dg

end Frame
end BMSZ.Analysis.Polar.Tangent
