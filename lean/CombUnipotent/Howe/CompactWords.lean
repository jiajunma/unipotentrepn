import CombUnipotent.Howe.CompactVelocity

/-!
# Compact words on the preimage of the real form

Use the matrix-model coordinates for the whole real compact subgroup,
including all components. The signature index only sets the positive
scale in the trace pairing on the given classical space.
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

open Analysis.RootDensity

def realElement (s : Cover G Q) (k : s.realCompact) : Q.realGroup :=
  ⟨s.rep k.val,k.prop.1⟩

def compactElement (s : Cover G Q) (k : s.realCompact) : Q.nativeModel.compact :=
  ⟨realElement s k,k.prop⟩

variable {R : Signature} (A : CartanAxes Q R)

def compactPlane (Q : ClassicalSpace V) : Submodule ℝ (Mat V) :=
  (Analysis.Polar.Lie.compactReal Q).map (matrices Q).toLinearMap

def planeAxis (i : CompactIndex Q) : compactPlane Q :=
  ⟨matrices Q (A.a i).val,_,⟨(A.a i).prop,A.fixed i⟩,rfl⟩

def planeCoordinate (i : CompactIndex Q) : compactPlane Q →L[ℝ] ℝ :=
  (((hs Q R (A.a i).val).comp
    (matrices Q).symm.toLinearMap).comp (compactPlane Q).subtype).toContinuousLinearMap

theorem plane_coordinates (x : compactPlane Q) :
    ∑ i, planeCoordinate A i x • planeAxis A i = x := by
  apply (compactPlane Q).subtype_injective
  obtain ⟨Y,hy,he⟩ := x.prop
  change matrices Q Y = x.val at he
  have h (i) : planeCoordinate A i x = hs Q R (A.a i).val Y := by
    change hs Q R _ ((matrices Q).symm x.val) = _
    rw [← he,AlgEquiv.symm_apply_apply]
  simp only [map_sum,map_smul,Submodule.subtype_apply,h,planeAxis]
  conv_rhs => rw [← he,← A.compact Y hy]
  simp only [map_sum,map_smul]

theorem plane_difference (k : s.realCompact) :
    compactMatrix Q (s.compactProjection k) - compactMatrix Q (s.compactProjection k⁻¹)
      ∈ compactPlane Q := by
  let u := compactElement s k
  refine ⟨_,⟨difference Q.nativeModel u.val,compact_difference Q.nativeModel u⟩,?_⟩
  change matrices Q (op Q.nativeModel u.val - op Q.nativeModel u.val⁻¹) = _
  rw [map_sub]
  change _ - _ = _ - matrices Q (s.rep k.val⁻¹).toLinearMap
  rw [map_inv s.rep]
  rfl

variable [TopologicalSpace s.realCompact] [CompactSpace s.realCompact]
  [IsTopologicalGroup s.realCompact] [T2Space s.realCompact]

theorem ClassicalCover.axis_chart (h : ClassicalCover s) (hc : CompactCoordinates s) :
    ∃ p : CompactIndex Q → ℝ → s.realCompact, (∀ i, Direction (p i)) ∧
      (∀ i, ProjectsTo (p i) (A.a i).val) ∧ SmallWords p := by
  choose p hp he using fun i ↦ h.compact_line hc ⟨(A.a i).val,(A.a i).prop,A.fixed i⟩
  refine ⟨p,hp,he,?_⟩
  apply small_words ((compactMatrix Q).comp s.compactProjection) (compactPlane Q)
    p (planeAxis A) (planeCoordinate A)
    (compactMatrix_continuous (p := s.compactProjection) hc.entries) _
    (fun k ↦ plane_difference k) hp he (plane_coordinates A)
  refine h.compact_kernel.subset fun k hk ↦ MonoidHom.mem_ker.mpr ?_
  exact compactMatrix_injective (hk.trans (map_one _).symm)

end BMSZ.AC
