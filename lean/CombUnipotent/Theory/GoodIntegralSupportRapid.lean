import CombUnipotent.Theory.GoodIntegralSupportWord
import CombUnipotent.Theory.GoodIntegralSupportCurry

/-! # Compactly supported smooth tests are Schwartz in every word -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology Metric BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Schwartz

variable {X P G V A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace P] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : G →* A} {u : V → G} {w a : X → P → G}

variable {f : G → ℂ}

theorem support_shift [FiniteDimensional ℝ X] [CompactSpace P]
    (hw : Word w) (hf : HasCompactSupport f) (r : G → ℂ) :
    UniformSupport (fun x (a : G × P) ↦ r a.1 * f (w x a.2 * a.1)) := by
  have := FiniteDimensional.proper ℝ X
  intro x
  let T := (closedBall x 1 ×ˢ (Set.univ : Set P)) ×ˢ tsupport f
  let g (v : (X × P) × G) := (w v.1.1 v.1.2)⁻¹ * v.2
  have hg : Continuous g := (hw.continuous.comp continuous_fst).inv.mul continuous_snd
  have ht : IsCompact T := ((isCompact_closedBall _ _).prod isCompact_univ).prod hf
  refine ⟨(g '' T) ×ˢ Set.univ,(ht.image hg).prod isCompact_univ,?_⟩
  filter_upwards [closedBall_mem_nhds x zero_lt_one] with y hy
  rintro ⟨b,p⟩ hp
  suffices f (w y p * b) = 0 by simp only [this,mul_zero]
  by_contra hn
  apply hp
  exact ⟨⟨((y,p),w y p * b),⟨⟨hy,Set.mem_univ _⟩,subset_tsupport f hn⟩,
    inv_mul_cancel_left _ _⟩,Set.mem_univ _⟩

variable (hu : Extension.Product {d | Direction d} u)
  (c : Extension.MatrixFrame B u) (hc : Continuous B) {r : G → ℝ}

include hu c hc in
theorem compact_rapid (hr : Continuous r) (hf : HasCompactSupport f)
    (hs : ∀ y, ContDiff ℝ ∞ (fun x ↦ f ((y * u x)⁻¹))) : Rapid r f := by
  intro X _ _ _ K _ _ w hw n
  have ha : Word (fun x (p : G × K) ↦ w x p.2 * p.1) :=
    (hw.change (ContinuousLinearMap.id ℝ X) continuous_snd).mul (.compact _ continuous_fst)
  have hm := parameter hu c hc (f := fun z ↦ f z⁻¹) hs (inverse_word ha)
  simp only [inv_inv] at hm
  let R (g : G) := (r g : ℂ)^n
  have hR : Continuous (fun p : G × K ↦ R p.1) :=
    ((hr.comp continuous_fst).ofReal.pow n)
  exact (hm.weight hR).uniform_compact (support_shift hw hf R)

include hu c hc in
theorem Full.compact {L : Type} [AddCommGroup L] [Module ℂ L] [UniformSpace L]
    {e : G → L →L[ℂ] ℂ} (h : Full r e) (hr : Continuous r)
    (hf : HasCompactSupport f) (hs : ∀ y, ContDiff ℝ ∞ (fun x ↦ f ((y * u x)⁻¹))) :
    ∃ z : L, ∀ g, e g z = f g :=
  h.realizes f (compact_rapid hu c hc hr hf hs)

end Directional.Schwartz

end BMSZ.Theory.GoodIntegral
