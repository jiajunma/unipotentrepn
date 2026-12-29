import CombUnipotent.BVDual.Components

/-! # Consequences of the maximal-ideal variety formula for the PBW support test -/

noncomputable section
namespace BMSZ.Theory.BVDual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalSpace Orbit Orbit.Levi Counting DualPart Module MixedBound GoodOscillator
open scoped Classical

variable {D : LocalData} [LocalAssumptions D] {S : Stage}
  (P : Central.Parameters D S)
  (h : OrbitInput S.rows (root S.sig.kind))
  (u : OrbitFrame S) (v : Realization S.toClassicalGroup S.dirs)

variable (hav : variety v P.ideal = shapeClosure S.space (bvCols S.rows (root S.sig.kind)))

include h hav

theorem rank_equations :
    variety v P.ideal = AC.rankLocus S.space u.orbit := by
  rw [u.orbit_good h,hav,dual_closure h]

theorem stable_contains {x : Module.End ℂ S.V} (hx : x ∈ shape S.space u.orbit) :
    specialSet S.space x ⊆ variety v P.left := by
  rw [component_eq h u hx,← stable_ideal P h,rank_equations P h u v hav]
  intro y hy
  exact ⟨hy.1,fun i ↦ (hy.2 i).le⟩

theorem lower_inclusion : ContainsDual v u P := by
  have ht : (shape S.space u.orbit).Nonempty := by
    rw [u.orbit_good h]
    exact dual_orbit h
  obtain ⟨x,hx⟩ := ht
  exact ⟨x,hx.1,hx.2,stable_contains P h u v hav hx⟩

theorem dimension_lower (hd : OrbitBounds S) : MaximalDimension v u P :=
  maximal_lower v u P hd (lower_inclusion P h u v hav)

end BMSZ.Theory.BVDual
