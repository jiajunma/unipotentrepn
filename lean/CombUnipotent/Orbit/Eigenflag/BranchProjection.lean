import CombUnipotent.Orbit.Eigenflag.LineBranch
import CombUnipotent.Orbit.Eigenflag.GraphAgreement

/-! # Common coordinates separate directions of lines on one branch -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {s : ℂ} {k i : ℕ}

open MvPolynomial

variable {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}

open AdicCompletion
variable {y : C.g × ℂ}
variable {z : C.g × ℂ} {r : minimalPrimes (image_completion T xs k b)}

omit [FiniteDimensional ℂ V] [Finite τ] in
/-- The completed line map remembers its ambient direction. -/
theorem line_map.direction {g : image_completion T xs k b →ₐ[ℂ] MvPowerSeries Unit ℂ}
    (hg : line_map T xs k b y g) (hl : line_map T xs k b z g) : y = z := by
  apply b.injective
  funext i
  have h := (hg (X i)).symm.trans (hl (X i))
  rw [expansion_map,expansion_map] at h
  have hi := MvPolynomial.coe_injective Unit ℂ h
  have he := congrArg (aeval (fun _ : Unit ↦ (1 : ℂ))) hi
  rw [line_eval,line_eval,one_smul,one_smul,aeval_X,aeval_X] at he
  exact he

omit [FiniteDimensional ℂ V] [Finite τ] in
/-- Projection to the common coordinates separates directions
of lines on any single branch. -/
theorem branch_projection_injective {σ : Type} [Finite σ]
    {E : Type*} [AddCommGroup E] [Module ℂ E] {u : E ≃ₗ[ℂ] (σ → ℂ)}
    {q : (C.g × ℂ) →ₗ[ℂ] E} {W : σ → MvPolynomial τ ℂ}
    {ι : Type*} {v : image_completion T xs k b →ₐ[ℂ] (ι → MvPowerSeries σ ℂ)}
    {s : image_completion T xs k b}
    (hv : GraphFamily v (fun i ↦ image_class T xs k b (W i)) s)
    (hw : linear_model b u q W)
    (hy : line_on_branch T xs k b y r.val) (hz : line_on_branch T xs k b z r.val)
    (he : q y = q z) : y = z := by
  obtain ⟨g,hg,hp⟩ := hy
  obtain ⟨l,hl,hr⟩ := hz
  have := origin_complete (K := ℂ) (σ := Unit)
  have h : g = l := by
    refine hv.agree (origin Unit ℂ) hp hr fun i ↦ ?_
    rw [hg,hl]
    apply congrArg (expand_at_zero Unit ℂ)
    apply line_eq
    intro a
    rw [hw,hw,map_smul q,map_smul q,he]
  subst l
  exact hg.direction hl

end BMSZ.Orbit.Eigenflag
