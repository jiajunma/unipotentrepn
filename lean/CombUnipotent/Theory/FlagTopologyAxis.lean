import CombUnipotent.Theory.FlagTopologyMatrix

/-! # Continuity of the real split coordinates -/

noncomputable section

namespace BMSZ.Theory.FlagTopology
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open Analysis.SectionTen.InductionStep
open FineMatrix.Native (full restricted character)
open Topology
open scoped Classical Matrix

open GenuineCartan (Plane scale group torus phase)
variable {n : ℕ}

theorem continuous_scale (v : Plane n) : Continuous fun a : Torus n ↦ scale a v := by
  apply Continuous.prodMk
  · exact continuous_pi fun i ↦ (Complex.continuous_ofReal.comp
      (Units.continuous_val.comp (continuous_apply i))).mul continuous_const
  have hc (i : Fin n) : Continuous fun a : Torus n ↦ (a i).val :=
    Units.continuous_val.comp (continuous_apply i)
  exact continuous_pi fun i ↦
    (Complex.continuous_ofReal.comp ((hc i).inv₀ (fun a ↦ (a i).ne_zero))).mul continuous_const

theorem continuous_torus : Continuous (torus n) := continuous_fst.comp continuous_subtypeVal

theorem continuous_phase : Continuous (phase n) :=
  Units.continuous_val.comp (continuous_snd.comp continuous_subtypeVal)

end BMSZ.Theory.FlagTopology
