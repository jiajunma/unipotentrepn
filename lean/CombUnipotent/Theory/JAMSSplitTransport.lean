import CombUnipotent.Theory.JAMSSplitPaths
import CombUnipotent.Theory.JAMSSplitCasimir
import Mathlib.Analysis.Complex.RealDeriv

/-! # Conjugation of the split root operators on the original vector space -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Analysis InducedUnitary

variable {G : Type} [Group G] {X : Action G}
  {d : Family.linear.U 2 →ₐ[ℂ] Module.End ℂ X.V}

/-- Transport a generator by the action of a group element inducing
the indicated change of real coordinates. -/
def Transports (X : Action G) (d : Family.linear.U 2 →ₐ[ℂ] Module.End ℂ X.V)
    (g : G) (r : RealGL 2) (Y : RealTwoMat) : Prop :=
  ∀ v, X.act g (rootAction X d Y v) =
    rootAction X d (r.val * Y * (r⁻¹).val) (X.act g v)

theorem split_roots (a : ℝ → G) (hd : Family.Killed (linearValues [1, 1]) d)
    (he : ∀ t, Transports X d (a t) (torusGL t) splitE)
    (hf : ∀ t, Transports X d (a t) (torusGL t) splitF) :
    RootIdentities (fun t ↦ operators X (a t)) (rootAction X d splitH)
      (rootAction X d splitK) (rootAction X d splitE) (rootAction X d splitF) := by
  obtain ⟨h₁, h₂, h₃⟩ := singular_roots X d hd
  refine ⟨h₁, h₂, h₃, ?_, ?_⟩
  · intro t v
    change rootAction X d splitE (X.act (a t) v) = b t • X.act (a t) (rootAction X d splitE v)
    have h : Real.exp (-2 * t) • ((torusGL t).val * splitE * ((torusGL t)⁻¹).val) = splitE := by
      rw [inverse_direction torus_direction, torus_val, torus_val, neg_neg]
      exact diagonal_conjugate_upper t
    rw [he t v, b, ← LinearMap.smul_apply, ← root_scale, h]
  · intro t v
    have h : (torusGL t).val * splitF * ((torusGL t)⁻¹).val = Real.exp (-2 * t) • splitF := by
      rw [inverse_direction torus_direction, torus_val, torus_val, neg_neg]
      exact diagonal_conjugate_lower t
    have e := hf t v
    rw [h, root_scale, LinearMap.smul_apply] at e
    exact e

theorem split_shear (k u : ℝ → G)
    (hk : ∀ t, Transports X d (k t) (rotGL t) splitF)
    (hu : ∀ t, Transports X d (u t) (lowGL t) splitF)
    (v : X.V) (s t : ℝ) :
    let w := X.act (k t) (X.act (u s) v)
    X.act (k t) (X.act (u s) (rootAction X d splitF v)) =
      ((Real.sin t * Real.cos t : ℝ) : ℂ) • rootAction X d splitH w -
      ((Real.sin t ^ 2 : ℝ) : ℂ) • rootAction X d splitK w +
      ((Real.cos t ^ 2 - Real.sin t ^ 2 : ℝ) : ℂ) • rootAction X d splitF w := by
  have h : (lowGL s).val * splitF * ((lowGL s)⁻¹).val = splitF := by
    rw [inverse_direction low_direction, low_val, low_val]
    exact shear_conjugate_lower s
  have e : (rotGL t).val * splitF * ((rotGL t)⁻¹).val =
      (Real.sin t * Real.cos t) • splitH - (Real.sin t ^ 2) • splitK +
      (Real.cos t ^ 2 - Real.sin t ^ 2) • splitF := by
    rw [inverse_direction rot_direction, rot_val, rot_val]
    exact rotation_conjugate_lower t
  dsimp only
  rw [hu s v, h, hk t, e, root_add, root_sub, root_scale, root_scale, root_scale]
  rfl

end BMSZ.Theory.Paper.JAMS.RankTwo
