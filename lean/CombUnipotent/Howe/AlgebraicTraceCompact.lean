import CombUnipotent.Howe.CompactWords
import CombUnipotent.Howe.TraceInteraction

/-!
# The trace tensor and the compact real form

The adjoint operation in the matrix trace calculation is exactly
conjugation in the covariance identity of the algebraic module.
-/

noncomputable section
namespace BMSZ.AC

open Module LinearMap Analysis.Polar.Lie Analysis.RootDensity
open ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.HarishChandra
open scoped ComplexConjugate

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X]
  {Q : ClassicalSpace V} {s : Cover G Q} {R : Signature}

attribute [local instance] ClassicalSpace.realTopology
variable [FiniteDimensional ℂ V] (M : HC s X) (A : CartanAxes Q R)

def definingCompact (s : Cover G Q) : s.realCompact →* Module.End ℂ V :=
  (definingAction s).comp s.realCompact.subtype

def HC.onCompact : s.realCompact →* Module.End ℂ X :=
  M.K.comp s.realCompact.subtype

theorem HC.real_covariance (k : s.realCompact) (Z : real Q) :
    M.realD (adjointOp Q.nativeModel (realElement s k) Z) * M.onCompact k =
      M.onCompact k * M.realD Z := by
  have e : realInclusion Q (adjointOp Q.nativeModel (realElement s k) Z) =
      (⟨(s.rep k.val).conj Z.val,Q.conj_mem_g (s.compact k.val).1 Z.prop.1⟩ : Q.g) := by
    apply Subtype.ext
    rfl
  apply LinearMap.ext
  intro x
  change M.D (realInclusion Q _) (M.onCompact k x) = _
  rw [e]
  exact (M.cov k.val (realInclusion Q Z) x).symm

theorem defining_compact_laplace (k : s.realCompact) :
    Commute (laplace fun i ↦ (A.a i).val) (definingCompact s k) :=
  A.laplace_commutes Q.nativeModel (real Q).subtype (compactElement s k) _
    fun Z ↦ LinearMap.ext (adjointOp_apply Q.nativeModel _ Z)

theorem HC.compact_laplace (k : s.realCompact) :
    Commute (laplace fun i ↦ M.realD (A.a i)) (M.onCompact k) :=
  A.laplace_commutes Q.nativeModel M.realD (compactElement s k) _ (M.real_covariance k)

omit [FiniteDimensional ℂ V] in
theorem defining_grading (k : s.realCompact) :
    Commute Q.S (definingCompact s k) := by
  have h : Q.theta (definingCompact s k) = definingCompact s k :=
    (theta_eq _).mpr (s.compact k.val).2
  apply LinearMap.ext
  intro v
  have e := DFunLike.congr_fun h (Q.S v)
  rw [Q.theta_apply,Q.S_sq] at e
  exact e

theorem HC.tensor_onCompact (k : s.realCompact) :
    Commute (A.tensor M.realD) (homAction (definingCompact s) M.onCompact k) := by
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro v
  have e : op Q.nativeModel (realElement s k)⁻¹ = definingCompact s k⁻¹ := by
    change _ = (s.rep k.val⁻¹).toLinearMap
    rw [map_inv s.rep]
    rfl
  have d := A.tensor_equivariant Q.nativeModel M.realD (realElement s k)
    (M.onCompact k) (M.real_covariance k) f v
  rw [e] at d
  exact d

omit [FiniteDimensional ℂ V] in
theorem HC.tensor_parts (U : M.Parts) :
    ∀ f ∈ maps V U.val, A.tensor M.realD f ∈ maps V U.val := by
  intro f hf
  apply mem_maps.mpr
  intro v
  rw [tensor_axes]
  exact U.val.sum_mem fun _ _ ↦ U.prop.2 _ _ (mem_maps.mp hf _)

end BMSZ.AC
