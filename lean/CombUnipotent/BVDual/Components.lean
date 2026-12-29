import CombUnipotent.BVDual.DualShape

/-! # The determinant component on a good-parity dual orbit -/

noncomputable section
namespace BMSZ.Theory.BVDual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalSpace Orbit Orbit.Levi Counting DualPart Module MixedBound GoodOscillator
open scoped Classical

variable {D : LocalData} [LocalAssumptions D] {S : Stage}
  (P : Central.Parameters D S)
  (h : OrbitInput S.rows (root S.sig.kind))
  (u : OrbitFrame S) (v : Realization S.toClassicalGroup S.dirs)

theorem orthogonal_root (he : S.space.ε = 1) :
    root S.sig.kind = .Bplus ∨ root S.sig.kind = .D := by
  rw [dual_form] at he
  cases k : S.sig.kind <;> norm_num [k,Orbit.orthogonal] at he
  all_goals simp [root]

include h

theorem odd_or_empty (he : S.space.ε = 1) :
    ¬ EvenRows (bvCols S.rows (root S.sig.kind)) ∨ finrank ℂ S.V = 0 := by
  by_cases hc : root S.sig.kind = .D → S.rows ≠ []
  · have hs := bv_first_gt_second h ((orthogonal_root he).imp_right Or.inr) hc
    exact Or.inl (fun h' ↦ hs.ne' (h' 0))
  push Not at hc
  right
  rw [← dual_size h,hc.1,hc.2]
  rfl

theorem one_component {x y : Module.End ℂ S.V}
    (hx : x ∈ shape S.space (bvCols S.rows (root S.sig.kind))) (hy : y ∈ S.space.g) :
    SpecialOrbit S.space x y ↔ HasColumns y (bvCols S.rows (root S.sig.kind)) := by
  refine ⟨fun hxy ↦ hxy.columns hx.2,fun hh ↦ ?_⟩
  by_cases he : S.space.ε = 1
  · rcases odd_or_empty h he with h'|h'
    · exact (special_of_odd hx.1 hy hx.2 h').mpr hh
    have : Subsingleton S.V := Module.finrank_zero_iff.mp h'
    exact ⟨1,S.space.isometryGroup.one_mem,fun _ ↦ by simp [h'],fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨f,hf,hxy⟩ := (nilpotent_isometry rfl hx.1 hy hx.2).mpr hh
  exact ⟨f,hf,fun h' ↦ (he h').elim,hxy⟩

theorem component_eq {x : Module.End ℂ S.V} (hx : x ∈ shape S.space u.orbit) :
    specialSet S.space x = shape S.space u.orbit := by
  rw [u.orbit_good h] at hx ⊢
  ext y
  exact ⟨fun hy ↦ ⟨hy.skew hx.1,hy.columns hx.2⟩,fun hy ↦
    (one_component h hx hy.1).mpr hy.2⟩

end BMSZ.Theory.BVDual
