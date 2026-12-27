import CombUnipotent.Theory.OrthogonalCartanBasis

/-! # The split torus inside the given stage's determinant kernel -/

noncomputable section

namespace BMSZ.Theory.OrthogonalCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open GenuineCartan (Plane scale)
open ClassicalSpace (Coord orthogonal)
open FineMatrix.RealO (split split_pad pad split_dot split_star)
open scoped Classical ComplexConjugate

open Analysis (Kind)
open GoodUnitary (Slots)
open FineMatrix (Frame)
open Analysis.SectionTen.InductionStep
open FineMatrix.Native (restricted special)
open GenuineCartan (block block_apply)
variable {s : Kind} {n r : ℕ} {b : DualPart} {S : ClassicalGroup} (d : S.CoverData)
    (hm : S.sig.kind ≠ .M) {F : Frame S.space n} (B : Basis F r)

def matrix : special S →* (orthogonal n (n+r)).realGroup :=
  B.coordinate.toMonoidHom.comp (restricted S).act

include d hm in
theorem matrix_injective : Function.Injective (matrix B) :=
  B.coordinate.injective.comp (S.matrix.rep.injective.comp
    ((d.linear hm).comp (Subtype.val_injective)))

theorem matrix_det (v : special S) : LinearMap.det (matrix B v).val.toLinearMap = 1 :=
  (B.det ((restricted S).act v)).trans v.property

theorem onto (u : (orthogonal n (n+r)).realGroup) (hu : LinearMap.det u.val.toLinearMap = 1) :
    ∃ v, matrix B v = u := by
  have he := B.det (B.coordinate.symm u)
  rw [MulEquiv.apply_symm_apply] at he
  obtain ⟨v,hv⟩ := (restricted S).covers _ (he.symm.trans hu)
  exact ⟨v,by
    change B.coordinate ((restricted S).act _) = _
    rw [hv,MulEquiv.apply_symm_apply]⟩

theorem maximal (v : special S) (hv : (matrix B v).val ∈ (orthogonal n (n+r)).compactGroup) :
    v ∈ (restricted S).compact :=
  GenuineCartan.maximal B.u B.hJ B.hL B.hB ((restricted S).act v) hv

def includeH : Torus n →* special S where
  toFun a := (onto B _ (axis_det a r)).choose
  map_one' := (matrix_injective d hm B) (by
    rw [(onto B _ (axis_det 1 r)).choose_spec,map_one,map_one])
  map_mul' a b := (matrix_injective d hm B) (by
    rw [(onto B _ (axis_det _ r)).choose_spec,map_mul,map_mul,
      (onto B _ (axis_det a r)).choose_spec,(onto B _ (axis_det b r)).choose_spec])

theorem projects (a : Torus n) : matrix B (includeH d hm B a) = axis n r a :=
  (onto B _ (axis_det a r)).choose_spec

theorem injective : Function.Injective (includeH d hm B) := by
  intro a b he
  exact axis_injective ((projects d hm B a).symm.trans
    ((congrArg (matrix B) he).trans (projects d hm B b)))

theorem preimage (v : special S) (a : Torus n) (hv : matrix B v = axis n r a) :
    includeH d hm B a = v :=
  matrix_injective d hm B ((projects d hm B a).trans hv.symm)

theorem realizes (B : Basis F (spare s)) (hs : s = .B ∨ s = .C ∨ s = .D)
    {g : SignedPerm (Fin n)} (hg : g ∈ splitWeyl s n) :
    ∃ v : (restricted S).compact, ∀ a,
      v.val * includeH d hm B a = includeH d hm B (pull g a) * v.val := by
  obtain ⟨v,hv⟩ := onto B (representative g _)
    ((determinant_one g (spare_cases s)).mpr ((criterion hs g).mpr hg))
  refine ⟨⟨v,maximal B _ (by rw [hv]; exact (compact g _).property)⟩,?_⟩
  intro a
  apply matrix_injective d hm B
  dsimp only
  rw [map_mul,map_mul,projects,projects,hv,action]

end BMSZ.Theory.OrthogonalCartan
