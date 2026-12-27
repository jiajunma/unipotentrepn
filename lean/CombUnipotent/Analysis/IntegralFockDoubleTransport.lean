import CombUnipotent.Analysis.IntegralFockDoubleMatrixMap
import CombUnipotent.Analysis.OpenCellCompactMetaplecticLift

/-! # Lifting an isometry of defining spaces to the standard groups -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.MatrixChange
open Heisenberg RootDensity Symplectic Symplectic.Two Positive.ClassicalRoots OrthogonalSum

variable {A U : ClassicalGroup} (D : MatrixChange A U) (a : A.CoverData) (u : U.CoverData)

theorem grading (x) : D.e (A.space.S x) = U.space.S (D.e x) := by
  rw [A.space.S_apply,U.space.S_apply,map_smul,D.grade,A.native.matched.d,U.native.matched.d,D.sig]

theorem project_det (g : A.G) (v : U.G) (he : U.native.cover.proj v = D.project g) :
    gradeDet U.native.defining v = gradeDet A.native.defining g := by
  change LinearMap.det (positive U.space (U.matrix.rep (U.native.cover.proj v))) =
    LinearMap.det (positive A.space (A.matrix.rep (A.native.cover.proj g)))
  rw [he,D.project_eq]
  symm
  apply Fock.det_of_equiv D.e
  intro x
  let b := A.matrix.rep (A.native.cover.proj g)
  change D.e (b.val (plus A.space x) + minus A.space x) =
    D.e (b.val (D.e.symm (plus U.space (D.e x)))) + minus U.space (D.e x)
  have h : plus U.space (D.e x) = D.e (plus A.space x) := by
    rw [plus_apply,plus_apply,map_smul,map_add,D.grading]
  rw [h,D.e.symm_apply_apply,map_add,minus_apply,minus_apply,map_smul,map_sub,D.grading]

include a u in
theorem lift : ∃ m : A.G →* U.G, Continuous m ∧
    (∀ g, U.native.cover.proj (m g) = D.project g) ∧
    ∀ k : A.native.K, u.standard.line.value (m k) = a.standard.line.value k := by
  have hs : A.sig.kind = U.sig.kind := congrArg Signature.kind D.sig
  by_cases h : A.sig.kind = .M
  · exact NativeMiddle.lift a u h (hs.symm.trans h) D.project D.project_continuous
      D.project_compact (fun k ↦ D.project_det k)
  have h' : U.sig.kind ≠ .M := fun e ↦ h (hs.trans e)
  let e := MulEquiv.ofBijective U.native.cover.proj ⟨u.linear h',U.native.cover.onto⟩
  have hc : Continuous e.symm :=
    (U.native.cover.openMap.isQuotientMap U.native.cover.cont
      U.native.cover.onto).continuous_iff.mpr (continuous_id.congr
        fun x ↦ (e.symm_apply_apply x).symm)
  let m := e.symm.toMonoidHom.comp D.project
  have hm (g) : U.native.cover.proj (m g) = D.project g := e.apply_symm_apply _
  refine ⟨m,hc.comp D.project_continuous,hm,fun k ↦ ?_⟩
  classical
  simp only [Standard.line,CompactLine.canonical,dite_eq_right h,dite_eq_right h',
    CompactLine.ofLinear,hs]
  split
  · exact D.project_det _ _ (hm _)
  rfl

theorem lifts_compact {m : A.G →* U.G}
    (hm : ∀ g, U.native.cover.proj (m g) = D.project g) (k : A.native.K) :
    m k.val ∈ U.native.K := by
  change U.native.cover.proj _ ∈ U.matrix.compact
  rw [hm]
  exact D.project_compact k

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.MatrixChange
