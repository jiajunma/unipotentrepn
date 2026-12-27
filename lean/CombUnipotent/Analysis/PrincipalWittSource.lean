import CombUnipotent.Analysis.PrincipalWittThreeHaar

/-! # Concrete source Cartan data and Harish-Chandra estimates -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three
open MeasureTheory MeasureTheory.Measure Real

def dk : Measure K := haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
def dg : Measure G := haar

instance : dk.IsHaarMeasure := by unfold dk; infer_instance
instance : IsProbabilityMeasure dk where measure_univ := haarMeasure_self
instance : dg.IsHaarMeasure := by unfold dg; infer_instance

abbrev frame := data.matrices.frame
abbrev roots := data.matrices.roots
def scale := roots.scale dk dg

theorem scale_pos : 0 < scale := roots.scale_pos _ _

def cartan : Cartan (n := 1) dg (source.jacobian scale) := roots.cartan dk dg

theorem cartan_meas : Measurable cartan.coord := roots.cartan_meas _ _

theorem cartan_kak (g : G) : ∃ k l : K, g = k * frame.a (cartan.coord g 0) * l :=
  decomposition g

def hc : HC (2/2) 4 3 (fun r : Coord 1 ↦ frame.sphericalFunction dk (frame.a (r 0))) :=
  data.hc dk dg K_preserves

theorem cartan_axis (t : ℝ) (ht : 0 ≤ t) : cartan.coord (axis t) = fun _ ↦ t := by
  funext _
  exact data.matrices.radial_of_kak K_preserves (k := 1) (l := 1) ht (by
    rw [Subgroup.coe_one,one_mul,mul_one]
    rfl)

theorem cartan_one : cartan.coord 1 = 0 := by
  rw [← axis_one]
  exact cartan_axis _ le_rfl

end BMSZ.Analysis.Principal.Model.Witt.Three
