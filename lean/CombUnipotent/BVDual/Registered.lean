import CombUnipotent.BVDual.Application

/-! # The stable ideal formula from registered duality theorems -/

noncomputable section
namespace BMSZ.Theory.BVDual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalSpace Orbit Orbit.Levi Counting DualPart Module MixedBound GoodOscillator
open scoped Classical

variable {D : LocalData} [hBarbaschVogan : Fact (LocalData.BarbaschVoganOn D)]
  [hMetaplecticDuality : Fact (LocalData.MetaplecticDualityOn D)] {S : Stage}
  (P : Central.Parameters D S)
  (h : OrbitInput S.rows (root S.sig.kind))
  (u : OrbitFrame S) (v : Realization S.toClassicalGroup S.dirs)

variable (A : P.F.Action S.space.isometryGroup)

omit hMetaplecticDuality in
theorem Datum.ordinary {d : Datum S} (hr : d ∈ D.dualityModels S) : d.Ordinary :=
  hBarbaschVogan.out d hr

omit hBarbaschVogan in
theorem Datum.metaplectic {d : Datum S} (hr : d ∈ D.dualityModels S) : d.Metaplectic :=
  hMetaplecticDuality.out d hr

variable (hr : datum P v A ∈ D.dualityModels S)
include hr

theorem full_formula (ht : DualOrbit S.rows (root S.sig.kind)) :
    variety v P.ideal = shapeClosure S.space (fullColumns S) :=
  full_variety P v A (Datum.ordinary hr) (Datum.metaplectic hr) ht

include h

/-- JAMS Lemma 4.6, for the invariant character of Section 2.1. -/
theorem lemma_4_6 :
    variety v P.ideal = shapeClosure S.space (bvCols S.rows (root S.sig.kind)) :=
  lemma_4_6_of P h v A (Datum.ordinary hr) (Datum.metaplectic hr)

theorem any_maximal (I : TwoSidedIdeal S.R) (hi : Maximal (A.Admissible P.χ) I) :
    variety v I = shapeClosure S.space (bvCols S.rows (root S.sig.kind)) :=
  maximal_variety P h v A (Datum.ordinary hr) (Datum.metaplectic hr) I hi

theorem registered_ranks :
    variety v P.ideal = AC.rankLocus S.space u.orbit :=
  rank_equations P h u v (lemma_4_6 P h v A hr)

theorem registered_lower : ContainsDual v u P :=
  lower_inclusion P h u v (lemma_4_6 P h v A hr)

theorem registered_dimension (hd : OrbitBounds S) : MaximalDimension v u P :=
  dimension_lower P h u v (lemma_4_6 P h v A hr) hd

end BMSZ.Theory.BVDual
