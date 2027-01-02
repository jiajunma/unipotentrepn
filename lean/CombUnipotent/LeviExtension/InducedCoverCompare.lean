import CombUnipotent.LeviExtension.InducedCoverFibre
import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- Continuous lifts on a preconnected space agree once they agree at one point. -/
theorem radical_power_compare [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace W] [PreconnectedSpace W] (ρ : H →* M) [DiscreteTopology {z : H // ρ z = 1}] (f g : W → H) (hf : Continuous f) (hg : Continuous g) (h : ∀ x, ρ (f x) = ρ (g x)) (a : W) (ha : f a = g a) : f = g := by
  let q : W → {z : H // ρ z = 1} := fun x =>
    ⟨f x * (g x)⁻¹, radical_power_fibre ρ (f x) (g x) (h x)⟩
  have hq_cont : Continuous q := by
    dsimp only [q]
    exact (hf.mul hg.inv).subtype_mk _
  have hq : IsLocallyConstant q :=
    (IsLocallyConstant.iff_continuous q).mpr hq_cont
  funext x
  have hx := congrArg Subtype.val (hq.apply_eq_of_preconnectedSpace x a)
  change f x * (g x)⁻¹ = f a * (g a)⁻¹ at hx
  rw [ha, mul_inv_cancel] at hx
  exact mul_inv_eq_one.mp hx

end BMSZ.Theory.LeviExtension
