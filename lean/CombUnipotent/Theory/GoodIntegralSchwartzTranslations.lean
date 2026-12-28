import CombUnipotent.Theory.GoodIntegralSchwartzLift

/-! # Weak differentiation of all translates in a full Schwartz realization -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {r : G → ℝ} {f : G → ℂ} {d : ℝ → G}

variable {L : Type} [AddCommGroup L] [Module ℂ L] [UniformSpace L] [IsUniformAddGroup L]
  {e : G → L →L[ℂ] ℂ}
variable [FirstCountableTopology L] [CompleteSpace L]

/-- Every translate has a lift and all scalar tests differentiate against
the same lift of the derivative. -/
theorem Full.trajectory (a : Full r e) (h : Rapid r f) (hd : Direction d) :
    ∃ x y : ℝ → L, (∀ s g, e g (x s) = f (d s * g)) ∧
      (∀ s g, e g (y s) = first d f (d s * g)) ∧ Continuous x ∧ Continuous y ∧
      ∀ (H : L →L[ℂ] ℂ) t, HasDerivAt (fun s ↦ H (x s)) (H (y t)) t := by
  let : PolynormableSpace ℂ L := a.locally_convex
  choose x hx using fun t ↦ a.realizes _ (h.shift (d t))
  choose y hy using fun t ↦ a.realizes _ ((h.first hd).shift (d t))
  have cy := a.continuous (h.first hd) hd hy
  refine ⟨x,y,hx,hy,a.continuous h hd hx,cy,fun H t ↦ ?_⟩
  refine curve e a.separates cy ?_ H t
  intro g s
  simp only [hx,hy]
  exact h.derivative_at hd g s

/-- Left translation on the full Schwartz space is differentiable in
the weak sense needed before averaging over the stabilizer. -/
theorem Full.translations (a : Full r e) : Translations e := by
  intro d hd z
  have hi : Direction (fun t ↦ (d t)⁻¹) :=
    ⟨hd.cont.inv,by rw [hd.zero,inv_one],fun s t ↦ by rw [add_comm,hd.add,mul_inv_rev]⟩
  obtain ⟨x,y,hx,_,_,_,hxy⟩ := a.trajectory (a.rapid z) hi
  exact ⟨y 0,x,fun H ↦ hxy H 0,Eventually.of_forall hx⟩

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
