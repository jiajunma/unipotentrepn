import CombUnipotent.Theory.PrincipalFlagOrdinary
import CombUnipotent.Theory.PrincipalFlagKernel

/-! # Every real upper unitriangular isometry has a unique lift in the indicated kernel -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n r : ℕ} {b : DualPart}
variable {D : Model C G} {F : Frame C n} {e : Fin n ≃ Slots b}

def Upper (A : Adapted F r) (e : Fin n ≃ Slots b) (v : C.realGroup) : Prop :=
  (LinearMap.toMatrix (A.basis e) (A.basis e) v.val.toLinearMap).IsUpperTriangular

def Unitriangular (A : Adapted F r) (e : Fin n ≃ Slots b) (v : C.realGroup) : Prop :=
  Upper A e v ∧ IsNilpotent (v.val.toLinearMap - 1)

theorem det_one {A : Adapted F r} {v : C.realGroup} (hv : Unitriangular A e v) :
    LinearMap.det v.val.toLinearMap = 1 := by
  let t := LinearMap.toMatrixAlgEquiv (A.basis e)
  obtain ⟨m,hm⟩ := hv.2
  have hu : IsNilpotent (t v.val.toLinearMap - 1) :=
    ⟨m,by rw [← map_one t,← map_sub,← map_pow,hm,map_zero]⟩
  have h := (upper_unipotent hv.1).mp hu
  rw [← LinearMap.det_toMatrix (A.basis e),Matrix.det_of_isUpperTriangular hv.1]
  simp [h]

theorem exists_preimage (D : Model C G) {A : Adapted F r} (hr : r ≤ 1) {v : C.realGroup}
    (hv : Unitriangular A e v) : ∃ g : minimal D F e, D.act g.val = v := by
  obtain ⟨g,hg⟩ := D.covers v (det_one hv)
  exact ⟨⟨g,(A.recognition e D g hr).mpr (by rw [hg]; exact hv.1)⟩,hg⟩

open Analysis.SectionTen.InductionStep
open FineMatrix.Native (restricted full character)
variable {n r : ℕ} {b : DualPart} {S : ClassicalGroup}
    {F : Frame S.space n} {e : Fin n ≃ Slots b}

theorem ordinary_lift (d : S.CoverData) (hm : S.sig.kind ≠ .M)
    (B : OrthogonalCartan.Basis F r) (hr : r ≤ 1) (v : S.space.realGroup) :
    Unitriangular (ordinary B) e v ↔
      ∃! x : (Ordinary.cartan d hm B e).kernel, (restricted S).act x.val.val = v := by
  constructor
  · intro hv
    obtain ⟨g,hg⟩ := exists_preimage (restricted S) hr hv
    have ht : g ∈ (Ordinary.cartan d hm B e).kernel :=
      (Ordinary.kernel d hm B e hr g).mpr (by rw [hg]; exact hv.2)
    refine ⟨⟨g,ht⟩,hg,fun x hx ↦ Subtype.ext (Subtype.ext ?_)⟩
    exact OrthogonalCartan.matrix_injective d hm B (congrArg B.coordinate (hx.trans hg.symm))
  rintro ⟨x,rfl,_⟩
  exact ⟨(ordinary B).triangular x.val hr,(Ordinary.kernel d hm B e hr x.val).mp x.property⟩

theorem genuine_lift (d : S.CoverData) (hm : S.sig.kind = .M) (B : GenuineCartan.Basis F)
    (u : (full S).Lift F e (character S d)) (v : S.space.realGroup) :
    Unitriangular (genuine B) e v ↔
      ∃! x : (Cover.cartan d hm B u).kernel, (full S).act x.val.val = v := by
  constructor
  · intro hv
    obtain ⟨g,rfl⟩ := exists_preimage (full S) (Nat.zero_le _) hv
    exact Cover.lift d hm B u g hv.2
  rintro ⟨x,rfl,_⟩
  exact ⟨(genuine B).triangular x.val (Nat.zero_le _),
    ((Cover.unit d hm B u x.val).mp x.property).1⟩

end BMSZ.Theory.PrincipalFlag
