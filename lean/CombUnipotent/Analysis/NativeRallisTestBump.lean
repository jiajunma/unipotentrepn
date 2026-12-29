import CombUnipotent.Analysis.NativeRallisJets

/-!
# Smooth compact tests on a single local sheet

A small compact neighbourhood of the identity separates it from the
other points of the covering kernel. A smooth bump on the matrix space
vanishes near the entire boundary of that neighbourhood.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.Ordinary
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Filter Topology MeasureTheory
open WavefrontRow.Incidence.Germs.Column Directional Directional.Schwartz
open scoped Classical ContDiff

namespace Hecke
variable {G D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  {B : G →* D}

variable [T2Space G] [LocallyCompactSpace G] [FiniteDimensional ℝ D]

theorem small_test (hb : Continuous B) (hk : {g | B g = 1}.Finite)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ f : G → ℝ, (fun x ↦ (f x : ℂ)) ∈ testFunctions G ∧
      f 1 = 1 ∧ (∀ x, 0 ≤ f x) ∧ Function.support f ⊆ U := by
  have h0 : ({g | B g = 1} \ {(1:G)})ᶜ ∈ 𝓝 (1:G) :=
    (hk.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  obtain ⟨K,hK,hsub,hc⟩ := local_compact_nhds (inter_mem hU h0)
  have hd : IsCompact (B '' (K \ interior K)) := (hc.diff isOpen_interior).image hb
  have ha : (1:D) ∉ B '' (K \ interior K) := by
    rintro ⟨g,⟨hg,hn⟩,he⟩
    have hg' : g = 1 := by
      by_contra h
      exact (hsub hg).2 ⟨he,h⟩
    exact hn (hg'.symm ▸ mem_interior_iff_mem_nhds.mpr hK)
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (hd.isClosed.isOpen_compl.mem_nhds ha)
  let β : ContDiffBump (1:D) := ⟨r/4,r/2,by positivity,by linarith⟩
  let f := K.indicator (fun x ↦ β (B x))
  have hs : Function.support f ⊆ K := Set.support_indicator_subset
  have hj : locally_smooth B (fun x ↦ (f x : ℂ)) := by
    intro g
    by_cases hi : g ∈ interior K
    · refine ⟨fun x ↦ (β x : ℂ),Complex.ofRealCLM.contDiff.comp β.contDiff,?_⟩
      filter_upwards [mem_interior_iff_mem_nhds.mp hi] with x hx
      rw [show f x = _ from Set.indicator_of_mem hx (fun x ↦ β (B x))]
    refine ⟨fun _ ↦ 0,contDiff_const,?_⟩
    by_cases hg : g ∈ K
    · have hl : β.rOut < dist (B g) 1 := by
        have hz : r ≤ dist (B g) 1 :=
          le_of_not_gt fun hh ↦ he (Metric.mem_ball.mpr hh) ⟨g,⟨hg,hi⟩,rfl⟩
        exact (half_lt_self hr).trans_le hz
      filter_upwards [(isOpen_lt continuous_const (hb.dist continuous_const)).mem_nhds hl]
        with x hx
      have hβ : β (B x) = 0 := β.zero_of_le_dist (le_of_lt hx)
      by_cases h : x ∈ K <;> simp [f,h,hβ]
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hg] with x hx
    simp [f,show x ∉ K from hx]
  refine ⟨f,⟨HasCompactSupport.intro hc ?_,hj.jets hb⟩,?_,?_,hs.trans (fun _ h ↦ (hsub h).1)⟩
  · intro x hx
    simp [f,hx]
  · unfold f
    rw [Set.indicator_of_mem (mem_of_mem_nhds hK),map_one]
    exact β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)
  exact fun x ↦ Set.indicator_nonneg (fun _ _ ↦ β.nonneg) _

end Hecke
end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.Ordinary
