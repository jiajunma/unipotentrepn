import CombUnipotent.Howe.CompactCoordinates
import CombUnipotent.Analysis.IntegralFockDoubleMatrix
import CombUnipotent.Analysis.ThetaSmallWords
import CombUnipotent.Analysis.ThetaCartanAxes
import Mathlib.Topology.Algebra.Group.OpenMapping

/-!
# Compact matrix coordinates and one-parameter subgroups

The projected group is the real compact form from the matrix model.
The kernel of the projection has at most two points. Lift the matrix
exponential through this finite cover, with the lift starting at one.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.HarishChandra

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q}

open Analysis.Polar.Lie Analysis.OpenCell.Compact NormedSpace
open scoped Matrix.Norms.Operator
attribute [local instance] ClassicalSpace.realTopology
variable [FiniteDimensional ℂ V]

def compactMatrix (Q : ClassicalSpace V) : Q.compactGroup →* Mat V where
  toFun k := matrices Q k.val.toLinearMap
  map_one' := map_one (matrices Q)
  map_mul' g h := map_mul (matrices Q) g.val.toLinearMap h.val.toLinearMap

theorem compactMatrix_injective : Function.Injective (compactMatrix Q) :=
  fun _ _ e ↦ Subtype.ext (LinearEquiv.toLinearMap_injective ((matrices Q).injective e))

theorem compactMatrix_continuous {K : Type} [TopologicalSpace K] {p : K → Q.compactGroup}
    (h : ∀ u : Coordinate V, Continuous fun k ↦ u (p k).val.toLinearMap) :
    Continuous fun k ↦ compactMatrix Q (p k) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun k ↦ LinearMap.toMatrix Q.polarBasis Q.polarBasis (p k).val.toLinearMap i j)
  simp only [LinearMap.toMatrix_apply]
  exact h ((Q.polarBasis.coord i).comp (LinearMap.applyₗ (R := ℂ) (Q.polarBasis j)))

def compactFlow (A : compactReal Q) (t : ℝ) : Q.compactGroup :=
  ⟨exEquiv (matrices Q) (t • A.val),ex_compact (matrices Q)
    ((Analysis.Polar.Lie.compactReal Q).smul_mem t A.prop).1 ((Analysis.Polar.Lie.compactReal Q).smul_mem t A.prop).2⟩

theorem compactFlow_matrix (A : compactReal Q) (t : ℝ) :
    compactMatrix Q (compactFlow A t) = exp (t • matrices Q A.val) :=
  (ex_map (matrices Q) _).trans (congrArg exp (map_smul (matrices Q) _ _))

omit [FiniteDimensional ℂ V] in
theorem ClassicalCover.compact_kernel (h : ClassicalCover s) :
    (s.compactProjection.ker : Set s.realCompact).Finite := by
  obtain ⟨p,hp⟩ := h.square
  let f := fun k : s.realCompact ↦ s.vacuum k.val
  have he (k) (hk : k ∈ (s.compactProjection.ker : Set s.realCompact)) :
      s.rep k.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hk)
  have hi : Set.InjOn f (s.compactProjection.ker : Set s.realCompact) := by
    intro k hk l hl e
    exact Subtype.ext (h.faithful (Prod.ext ((he k hk).trans (he l hl).symm) e))
  apply Set.Finite.of_finite_image _ hi
  apply (Set.finite_singleton (-1 : ℂ) |>.insert 1).subset
  rintro _ ⟨k,hk,rfl⟩
  have d := hp 1
  rw [map_one,map_one,one_pow] at d
  apply sq_eq_one_iff.mp
  change s.vacuum k.val ^ 2 = 1
  rw [← hp,he k hk,d]

variable [TopologicalSpace s.realCompact] [CompactSpace s.realCompact]
  [IsTopologicalGroup s.realCompact] [T2Space s.realCompact]

theorem ClassicalCover.compact_line (h : ClassicalCover s) (hc : CompactCoordinates s)
    (A : compactReal Q) :
    ∃ p : ℝ → s.realCompact, Direction p ∧ ∀ t,
      compactMatrix Q (s.compactProjection (p t)) = exp (t • matrices Q A.val) := by
  obtain ⟨_,_,_,_,ht⟩ := Q.compact_topology
  have hM : Continuous (compactMatrix Q) := compactMatrix_continuous (p := id) ht
  have he := (hM.isClosedEmbedding compactMatrix_injective).isEmbedding
  have hp : Continuous s.compactProjection :=
    he.continuous_iff.mpr (compactMatrix_continuous (p := s.compactProjection) hc.entries)
  let B : Analysis.Positive.ClassicalRoots.Cover s.realCompact Q.compactGroup :=
    ⟨s.compactProjection,hp,s.compact_surjective,
      s.compactProjection.isOpenMap_of_sigmaCompact s.compact_surjective hp,
      h.compact_kernel.isCompact⟩
  have h₁ : Continuous (compactFlow A) := by
    apply he.continuous_iff.mpr
    simp only [Function.comp_def,compactFlow_matrix]
    exact exp_continuous.comp (continuous_id.smul continuous_const)
  have h₂ : compactFlow A 0 = 1 := by
    apply compactMatrix_injective
    rw [compactFlow_matrix,map_one,zero_smul,exp_zero]
  have h₃ (u t : ℝ) : compactFlow A (u+t) = compactFlow A u * compactFlow A t := by
    apply compactMatrix_injective
    rw [map_mul,compactFlow_matrix,compactFlow_matrix,compactFlow_matrix,add_smul]
    exact exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)
  obtain ⟨p,hz,ha,hu,heq⟩ := B.lift_line h.compact_kernel _ h₁ h₂ h₃
  exact ⟨p,⟨hu,hz,ha⟩,fun t ↦ (congrArg (compactMatrix Q) (heq t)).trans (compactFlow_matrix A t)⟩

end BMSZ.AC
