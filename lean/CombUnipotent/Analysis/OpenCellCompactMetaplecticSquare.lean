import CombUnipotent.Analysis.IntegralFockDoubleLift

/-! # The compact square root as an embedded compact group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open RootDensity Symplectic Symplectic.Two

namespace NativeMiddle

variable {A U : ClassicalGroup}
variable {X : ClassicalGroup} (d : X.CoverData)

def compactPair : X.native.K →* X.H × ℂ where
  toFun k := (X.native.cover.proj k,d.standard.line.value k)
  map_one' := Prod.ext (map_one _) d.standard.line.one
  map_mul' x y := Prod.ext (map_mul _ _ _) (d.standard.line.mul _ x.prop _ y.prop)

theorem compactPair_injective (h : X.sig.kind = .M) : Function.Injective (compactPair d) := by
  refine (injective_iff_map_eq_one _).mpr ?_
  intro u hu
  have he : X.native.cover.proj u = 1 := congrArg Prod.fst hu
  have hv : d.standard.line.value u = 1 := congrArg Prod.snd hu
  apply Subtype.ext
  apply d.standard.line.genuine h u _ hv
  change X.matrix.rep (X.native.cover.proj u) = (1:X.space.realGroup)
  rw [he,map_one]

theorem compactPair_embedding (h : X.sig.kind = .M) :
    Topology.IsEmbedding (compactPair d) := by
  let := X.native.compact
  have a : Continuous (fun u : X.native.K ↦ d.standard.line.value u) :=
    X.native.continuous_active d.finite d.standard.line (Or.inr (Or.inl h))
  exact (((X.native.cover.cont.comp continuous_subtypeVal).prodMk a).isClosedEmbedding
    (compactPair_injective d h)).isEmbedding

theorem compactPair_image (h : X.sig.kind = .M) (x : X.native.K) (z : ℂ) (hz : z ≠ 0)
    (he : z ^ 2 = gradeDet X.native.defining x) :
    ∃ y : X.native.K, compactPair d y = (X.native.cover.proj x,z) := by
  let a := d.standard.mp h
  let u : CompactLine.cover X.native.defining.space :=
    ⟨(X.native.defining.data.rep x,Units.mk0 z hz),x.prop,he⟩
  let y := a.equiv.symm u
  refine ⟨⟨y,y.prop⟩,Prod.ext ?_ ?_⟩
  · apply X.matrix.rep.injective
    change X.native.defining.data.rep y.val = X.native.defining.data.rep x.val
    rw [← a.over y]
    change (a.equiv (a.equiv.symm u)).val.1 = _
    rw [a.equiv.apply_symm_apply]
  · change d.standard.line.value y.val = z
    rw [CompactLine.unique d.standard.line (a.line d.standard.matched h)
      (Or.inr (Or.inl h)) X.onto y.prop]
    change a.root y.val = z
    rw [a.root_apply _ y.prop]
    change (a.equiv (a.equiv.symm u)).val.2.val = _
    rw [a.equiv.apply_symm_apply]
    rfl

end NativeMiddle
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
