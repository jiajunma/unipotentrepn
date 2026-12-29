import CombUnipotent.AC.ArcRational
import CombUnipotent.AC.ArcVelocity
import CombUnipotent.AC.ArcDerivative

/-! # Vanishing along the rational arc for every two-sided ideal -/

noncomputable section
namespace BMSZ.AC.Isometry
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical Topology ComplexConjugate
open Filter Graded
open Symbols UniversalEnvelopingAlgebra

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

variable [FiniteDimensional ℂ V]

namespace Arc

variable (A : Arc Q)

theorem derivative {a : ℂ} (ha : A.domain ∈ 𝓝 a)
    (φ : Module.Dual ℂ (algebra Q)) (u : algebra Q) :
    deriv (fun z ↦ φ (twist (A.r z) u)) a =
      φ (twist (A.r a) (comm (A.velocity a) u)) := by
  have h := A.tangent ha
  have hd := twist_derivative (A.local_zero a) h.1 h.2 u
    (φ.comp (twist (A.r a)).toLinearEquiv.toLinearMap)
  change HasDerivAt (fun z ↦ φ (twist (A.r a) (twist (A.localArc a z) u)))
    (φ (twist (A.r a) (comm (A.velocity a) u))) 0 at hd
  have he (z : ℂ) : A.r a * A.localArc a z = A.r (a+z) := by
    rw [localArc,mul_inv_cancel_left]
  simp_rw [← twist_mul,he] at hd
  have hv := hd.deriv
  rwa [deriv_comp_const_add (fun z ↦ φ (twist (A.r z) u)),add_zero] at hv

theorem zero (J : TwoSidedIdeal (algebra Q)) (φ : Module.Dual ℂ (algebra Q))
    (hφ : ∀ u ∈ J, φ u = 0) (u : algebra Q) (hu : u ∈ J) : φ (twist (A.r 1) u) = 0 := by
  let e := finBasis ℂ (matrixLie Q)
  let f (v : J) (z : ℂ) := φ (twist (A.r z) v.val)
  let c i (z : ℂ) := e.coord i (A.velocity z)
  let step (v : J) i : J :=
    ⟨comm (e i) v.val,J.sub_mem (J.mul_mem_left _ _ v.prop) (J.mul_mem_right _ _ v.prop)⟩
  apply zero_system f c step A.near A.last (fun v ↦ A.rational _ _)
    (fun i ↦ A.analytic_coord (e.coord i)) _ _ (⟨u,hu⟩ : J)
  · intro v
    dsimp only [f]
    rw [A.start,twist_one,hφ _ v.prop]
  intro v
  filter_upwards [eventually_eventually_nhds.mpr A.near] with z hz
  change deriv (fun t ↦ φ (twist (A.r t) v.val)) z = _
  rw [A.derivative hz,Finset.sum_apply]
  have he : comm (A.velocity z) v.val = ∑ i, c i z • (step v i).val := by
    conv => lhs; rw [← e.sum_repr (A.velocity z)]
    simp only [comm,map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,mul_smul_comm,
      smul_mul_assoc,← Finset.sum_sub_distrib,← smul_sub,c,step,Basis.coord_apply]
  rw [he,map_sum,map_sum]
  simp only [map_smul,Pi.mul_apply,smul_eq_mul,f]

theorem preserves (J : TwoSidedIdeal (algebra Q)) {u : algebra Q} (hu : u ∈ J) :
    twist (A.r 1) u ∈ J := by
  let I := J.asIdeal.restrictScalars ℂ
  change twist (A.r 1) u ∈ I
  apply (Submodule.Quotient.mk_eq_zero I).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  refine A.zero J (l.comp I.mkQ) ?_ _ hu
  intro v hv
  rw [LinearMap.comp_apply,show I.mkQ v = 0 from
    (Submodule.Quotient.mk_eq_zero I).mpr hv,map_zero]

end Arc

end BMSZ.AC.Isometry
