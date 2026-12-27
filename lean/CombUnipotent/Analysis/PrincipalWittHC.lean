import CombUnipotent.Analysis.PrincipalWittProfile

/-!
# Source estimates for the endpoint principal series from Witt coordinates
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt
open Real MeasureTheory

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {B K : Subgroup H} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [LocallyCompactSpace B] [MeasurableSpace B] [BorelSpace B]
  (D : Frame B K) (R : Roots D) (hK : NullOrbit D)
  (dk : Measure K) [IsProbabilityMeasure dk] [dk.IsHaarMeasure]
  (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]

include R dh in
theorem mass (r : ℝ) :
    (∫ k : K, exp (2*3*D.height (k * D.a r)) ∂dk) = 1 := by
  have : R.haar.IsHaarMeasure := R.isHaar
  have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  have e := D.jacobian dh R.haar dk (D.a r) (fun _ ↦ 1) continuous_const
  simp only [mul_one,integral_const,probReal_univ,one_smul,R.half,sq,← exp_add] at e
  convert e using 1
  congr 1
  funext k
  ring_nf

def projectionHC : HC (2/2) 4 3 (D.projection dk).xi :=
  profileHC dk (fun r (k : K) ↦ D.height (k * D.a r))
    (fun _ ↦ D.cont_height.comp (continuous_subtypeVal.mul continuous_const))
    (profile D hK) (by norm_num) (mass D R dk dh) 4

def sourceHC :
    HC (2/2) 4 3 (fun r : Coord 1 ↦ D.sphericalFunction dk (D.a (r 0))) := by
  rw [← show (D.projection dk).xi =
    fun r : Coord 1 ↦ D.sphericalFunction dk (D.a (r 0)) from funext (R.xi dk)]
  exact projectionHC D R hK dk dh

namespace Data
variable (A : Data B K) (h : ∀ (k : K) u v, form (A.act k u) (A.act k v) = form u v)

def hc : HC (2/2) 4 3 (fun r : Coord 1 ↦
      A.matrices.sphericalFunction dk (A.matrices.frame.a (r 0))) :=
  sourceHC A.matrices.frame A.matrices.roots (nullOrbit A.matrices.frame h) dk dh

end Data
end BMSZ.Analysis.Principal.Model.Witt
