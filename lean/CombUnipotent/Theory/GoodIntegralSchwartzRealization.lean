import CombUnipotent.Theory.GoodIntegralSchwartzGraph

/-! # Recovery of every rapidly decreasing function in the weighted graph -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {r : G → ℝ} {D : Set (ℝ → G)}
  {f : G → ℂ}

/-- Inverting the argument changes the multiplication side and sends
each differentiating direction to its inverse. -/
def diff (D : Set (ℝ → G)) (f : G → ℂ) : List ↥D → G → ℂ
  | [] => f
  | d :: w => first (fun t ↦ (d.val t)⁻¹) (diff D f w)

omit [IsTopologicalGroup G] in
theorem Rapid.coordinate (h : Rapid r f) (n : ℕ) :
    ∃ v : G →ᵇ ℂ, ∀ g, v g = (r g : ℂ)^n * f g := by
  obtain ⟨v,_,hv⟩ := h ℝ Unit _ (Word.compact (fun _ ↦ 1) continuous_const) n
  let p : C(Unit,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ ()
  refine ⟨ofNormedAddCommGroup (fun g ↦ v 0 g ()) (p.continuous.comp (v 0).continuous)
    ‖v 0‖ (fun g ↦ ((v 0 g).norm_coe_le_norm ()).trans ((v 0).norm_coe_le_norm g)),?_⟩
  intro g
  change v 0 g () = _
  rw [hv,one_mul]

theorem realizes (hD : ∀ d ∈ D, Direction d) (h : Rapid r f) :
    ∃ x : jets r D, ∀ g, read r D g x = f g := by
  have hi (d : D) : Direction (fun t ↦ (d.val t)⁻¹) := by
    have hd := hD _ d.prop
    exact ⟨hd.cont.inv,by rw [hd.zero,inv_one],fun s t ↦ by rw [add_comm,hd.add,mul_inv_rev]⟩
  have hu (w : List ↥D) : Rapid r (diff D f w) := by
    induction w with
    | nil => exact h
    | cons d w ih => exact ih.first (hi d)
  choose v hv using fun w n ↦ (hu w).coordinate n
  let z (w : List ↥D) (n : ℕ) := (v w n).compContinuous ⟨Inv.inv,continuous_inv⟩
  have he (w n a) : z w n a = (r a⁻¹ : ℂ)^n * diff D f w a⁻¹ := hv _ _ _
  have h₀ (w a) : z w 0 a = diff D f w a⁻¹ := by rw [he,pow_zero,one_mul]
  have hz : z ∈ jets r D := by
    refine ⟨fun w n a ↦ by rw [he w n a,h₀],fun w d a ↦ ?_⟩
    simp only [h₀,mul_inv_rev]
    exact (hu w).derivative (hi d) a⁻¹
  refine ⟨⟨z,hz⟩,fun g ↦ ?_⟩
  change z [] 0 g⁻¹ = _
  rw [h₀,inv_inv,diff]

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
