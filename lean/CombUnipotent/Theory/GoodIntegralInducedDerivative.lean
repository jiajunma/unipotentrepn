import CombUnipotent.Theory.GoodIntegralJetSections
import CombUnipotent.Theory.GoodIntegralCurve
import CombUnipotent.Theory.GoodOscillatorLinear

/-! # Continuous orbit derivatives tested at individual fibres -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.InductionStep GoodOscillator
open Filter Topology
open scoped Classical

namespace Directional

variable {S : ClassicalGroup}
  {W : Type} [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [CompleteSpace W]
  {G : Type} [Group G]

variable {E F : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} (M : Induction.Model S.G S.G F W χ ρ)

theorem VectorDerivatives.action (h : VectorDerivatives M)
    (hc : ∀ w, Continuous (fun g ↦ M.R g w)) : WeakAction (S := S) M.R := by
  have := SectionTen.Moment.separating (X := E)
  let e := fun p : S.G × (E →L[ℂ] ℂ) ↦ p.2.comp (M.fib.ev p.1)
  have he : ∀ x y, (∀ i, e i x = e i y) → x = y := by
    intro x y hx
    apply M.fib.separate
    intro z
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro l
    exact hx (z,l)
  refine ⟨hc,fun d hd ↦ ?_⟩
  obtain ⟨D,hD⟩ := h.generator M d hd
  refine ⟨D,fun w L ↦ ?_⟩
  have ht (p : S.G × (E →L[ℂ] ℂ)) (t : ℝ) :
      HasDerivAt (fun s ↦ e p (M.R (d s) w)) (e p (M.R (d t) (D w))) t := by
    have a : HasDerivAt (fun s ↦ e p (M.R (d (t+s)) w)) (e p (M.R (d t) (D w))) 0 := by
      simp only [hd.add,map_mul]
      change HasDerivAt (fun s ↦ p.2 (M.fib.ev p.1 (M.R (d t) (M.R (d s) w))))
        (p.2 (M.fib.ev p.1 (M.R (d t) (D w)))) 0
      simp only [M.rightW]
      simpa only [M.rightW] using hD w (M.b (d t) p.1) p.2
    rw [← sub_self t] at a
    simpa only [add_sub_cancel] using a.comp_sub_const t t
  have a := curve e he ((hc (D w)).comp hd.cont) ht L 0
  simp only [Function.comp_apply,hd.zero,map_one] at a
  exact a

end Directional
end BMSZ.Theory.GoodIntegral
