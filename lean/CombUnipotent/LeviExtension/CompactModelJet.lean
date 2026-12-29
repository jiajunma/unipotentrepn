import CombUnipotent.Theory.WavefrontColumnSupport
import CombUnipotent.Theory.WavefrontColumnTestChart
import CombUnipotent.Theory.GoodIntegralSchwartzConverse

/-! # Compact jets and the weighted graph -/

namespace BMSZ.Theory.LeviExtension
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact
open BMSZ.Analysis.OpenCell.Induction.Packing BMSZ.Theory.GoodIntegral.Directional
open BMSZ.Theory.WavefrontRow.Incidence.Germs.Column BoundedContinuousFunction
open scoped Classical

theorem chart_jet_value {G : Type} [Group G] [TopologicalSpace G]
    {f : G → ℂ} (hf : f ∈ testFunctions G)
    {d : ℝ → G} (hd : Direction d)
    (x : G) :
  HasDerivAt (fun t ↦ f (x*d t)) (deriv (fun t ↦ f (x*d t)) 0) 0 := by
  obtain ⟨g, _, hg⟩ := (hf.2 1).2 d hd
  exact (hg x).differentiableAt.hasDerivAt

theorem chart_weighted_test {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    {f : G → ℂ} (hf : f ∈ testFunctions G)
    {a : G → ℂ} (ha : Continuous a) :
  ∃ v : G →ᵇ ℂ, ∀ g, v g = a g * f g := by
  let t : G → ℂ := fun g => a g * f g
  have ht : Continuous t := ha.mul hf.2.continuous
  have hts : HasCompactSupport t := hf.1.mul_left
  have hK : IsCompact (tsupport t) := hts
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ht.continuousOn
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup t ht |C| ?_, ?_⟩
  · intro g
    by_cases hg : t g = 0
    · rw [hg, norm_zero]
      exact abs_nonneg C
    · exact (hC g (subset_tsupport t hg)).trans (le_abs_self C)
  · intro g
    rfl

theorem chart_inverse_test {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {B : G →* (W →L[ℝ] W)} {u : V → G}
    (hu : Extension.Product {d | Direction d} u)
    (c : Extension.MatrixFrame B u)
    (hb : Continuous B)
    {f : G → ℂ} (hf : f ∈ testFunctions G) :
  (fun g ↦ f g⁻¹) ∈ testFunctions G := by
  exact ⟨hf.1.comp_homeomorph (Homeomorph.inv G), Jets.inverse hu c hb hf.2⟩

theorem chart_jet_read {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {D : Set (ℝ → G)} {r : G → ℝ} {f : G → ℂ}
    (z : List D → ℕ → G →ᵇ ℂ)
    (he : ∀ w n a, z w n a = (r a⁻¹ : ℂ)^n * z w 0 a)
    (hd : ∀ w (d : D) a, HasDerivAt (fun t ↦ z w 0 (a * d.val t)) (z (d :: w) 0 a) 0)
    (hz : ∀ a, z [] 0 a = f a⁻¹) :
  ∃ x : Schwartz.jets r D, ∀ g, Schwartz.read r D g x = f g := by
  use ⟨z, he, hd⟩
  intro g
  change z [] 0 g⁻¹ = f g
  rw [hz, inv_inv]

theorem chart_rapid_of_jet {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {B : G →* (W →L[ℝ] W)} {u : V → G}
    (hu : Extension.Product {d | Direction d} u)
    (c : Extension.MatrixFrame B u)
    (hb : Continuous B)
    {f : G → ℂ} (h : ∃ x : Schwartz.jets (size B) {d | Direction d}, ∀ g, Schwartz.read (size B) {d | Direction d} g x = f g) :
  Schwartz.Rapid (size B) f := by
  obtain ⟨z, hz⟩ := h
  have he := Schwartz.rapid hb (D := {d | Direction d}) (fun _ h ↦ h) hu c z
  rwa [show (fun g ↦ Schwartz.read (size B) {d | Direction d} g z) = f from funext hz] at he

end BMSZ.Theory.LeviExtension
