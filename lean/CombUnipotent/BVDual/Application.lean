import CombUnipotent.BVDual.Comparison

/-! # Applying the two duality theorems to a full-group-stable ideal -/

noncomputable section
namespace BMSZ.Theory.BVDual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalSpace Orbit Orbit.Levi Counting DualPart Module MixedBound GoodOscillator
open scoped Classical

variable {D : LocalData} [LocalAssumptions D] {S : Stage}
  (P : Central.Parameters D S)
  (h : OrbitInput S.rows (root S.sig.kind))
  (u : OrbitFrame S) (v : Realization S.toClassicalGroup S.dirs)

variable (A : P.F.Action S.space.isometryGroup)

variable (ho : (datum P v A).Ordinary) (hm : (datum P v A).Metaplectic)

theorem columns (h : OrbitInput S.rows (root S.sig.kind)) :
    fullColumns S = bvCols S.rows (root S.sig.kind) := by
  rw [fullColumns,bvFull_good h,bvDiagram_columns]

include ho in
theorem ordinary_variety (hn : S.sig.kind ≠ .M)
    (ht : DualOrbit S.rows (root S.sig.kind)) :
    variety v P.ideal = shapeClosure S.space (fullColumns S) := by
  rw [← locus_eq]
  apply ho hn ht
  exact (A.maximal_iff P.duflo P.χ _).mpr rfl

include hm in
theorem metaplectic_variety (he : S.sig.kind = .M)
    (ht : DualOrbit S.rows (root S.sig.kind)) (hz : P.χ P.F.w = 0) :
    variety v P.ideal = shapeClosure S.space (fullColumns S) := by
  rw [he] at ht
  rw [P.equal hz,← locus_eq]
  exact hm he ht P.left P.left_max (TypeAPacket.maximal_spec P.duflo P.χ).2

include ho hm in
theorem full_variety (ht : DualOrbit S.rows (root S.sig.kind)) :
    variety v P.ideal = shapeClosure S.space (fullColumns S) := by
  by_cases he : S.sig.kind = .M
  · apply metaplectic_variety P v A hm he ht
    have hw := P.coordinate
    simp [he] at hw
    exact hw
  exact ordinary_variety P v A ho he ht

include h ho hm

theorem lemma_4_6_of :
    variety v P.ideal = shapeClosure S.space (bvCols S.rows (root S.sig.kind)) :=
  (full_variety P v A ho hm h.dualOrbit).trans (congrArg _ (columns h))

theorem maximal_variety (I : TwoSidedIdeal S.R) (hi : Maximal (A.Admissible P.χ) I) :
    variety v I = shapeClosure S.space (bvCols S.rows (root S.sig.kind)) := by
  rw [(stable_maximal P h A I).mp hi,← stable_ideal P h,lemma_4_6_of P h v A ho hm]

end BMSZ.Theory.BVDual
