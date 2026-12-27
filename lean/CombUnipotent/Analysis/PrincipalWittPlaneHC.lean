import CombUnipotent.Analysis.PrincipalWittCartan

/-!
# The two Harish-Chandra bounds for a doubled root
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Plane.Data
open MeasureTheory MeasureTheory.Measure Real Polar

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {B K : Subgroup G} (D : Data B K d)

theorem profile (k : K) : Witt.Profile (fun r ↦ (D.coord (k * D.a r)).1) := by
  let v := D.act (↑(k⁻¹) : G) light
  have hu : v.1+v.2.1 = 1 := by
    change trace v = 1
    rw [show v = D.act (↑(k⁻¹) : G) light by rfl,D.compact_trace]
    simp [trace,light]
  have h : norm v = 0 := (D.preserve _ _).trans light_norm
  unfold norm at h
  have hp : 0 ≤ v.1*v.2.1 := (sqLen_nonneg _).trans_eq (sub_eq_zero.mp h).symm
  refine ⟨v.1,0,v.2.1,by nlinarith,le_rfl,by nlinarith,by linarith,by nlinarith,?_⟩
  intro r
  rw [← D.trace_inverse,mul_inv_rev,D.a_inv,D.act_mul,D.a_action,trace,add_zero]
  simp only [mul_neg,neg_neg,Subgroup.coe_inv,v]

theorem cont_orbit (r : ℝ) : Continuous (fun k : K ↦ (D.coord (k * D.a r)).1) :=
  D.coord_cont.fst.comp (continuous_subtypeVal.mul continuous_const)

variable [MeasurableSpace B] [BorelSpace B] [LocallyCompactSpace B]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (dk : Measure K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]

include dg in
theorem jac (r : ℝ) :
    (∫ k : K, exp (2*d*(D.coord (k * D.a r)).1) ∂dk) = 1 := by
  have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  have e := D.iwasawa.jacobian dg D.db dk (D.a r) (fun _ ↦ 1) continuous_const
  simp only [mul_one,integral_const,probReal_univ,one_smul,D.half,sq,← exp_add] at e
  convert e using 1
  congr 1
  funext k
  ring_nf

def xi (t : Coord 1) := D.iwasawa.sphericalFunction dk (D.a (t 0))

def hc : HC (2/2) 4 d (D.xi dk) := by
  have h : D.xi dk = fun t : Coord 1 ↦
      ∫ k : K, exp (d * (D.coord (k * D.a (t 0))).1) ∂dk := by
    funext t
    simp only [xi,Positive.ANCoordinates.sphericalFunction,D.half]
  rw [h]
  exact Witt.profileHC dk (fun r (k : K) ↦ (D.coord (k * D.a r)).1)
    D.cont_orbit D.profile (Nat.cast_nonneg _) (D.jac dk dg) _

def outsideHC (A : Data B K 1) : HC (2/2) 4 1 (A.xi dk) := by
  simpa only [Nat.cast_one] using A.hc dk dg

def middleHC (A : Data B K 3) : HC (2/2) 4 3 (A.xi dk) := by
  simpa only [Nat.cast_ofNat] using A.hc dk dg

end BMSZ.Analysis.Principal.Model.Plane.Data
