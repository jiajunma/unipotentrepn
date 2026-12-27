import CombUnipotent.Theory.CentralDet

/-! # The two primitive ideals under the real adjoint action -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen TypeAPacket

namespace Central.Parameters

variable {D : LocalData} {S : Stage} {P : Parameters D S}

/-- The real adjoint action in Harish-Chandra coordinates. The
Pfaffian transforms as the top exterior power of the defining space. -/
structure Action (P : Parameters D S) where
  adj : ∀ g, Annihilator.Adjoint S.dirs g
  fixed : ∀ g z, (adj g).ad (S.center.incl z) = S.center.incl z
  pfaffian : ∀ g, (adj g).ad P.F.w.val = det S g • P.F.w.val

namespace Action
variable (A : Action P)

theorem invariant (g : S.G) (z : S.Z) :
    (A.adj g).ad (P.F.inv z).val = (P.F.inv z).val := by
  rw [P.input,A.fixed]

variable [LocalAssumptions D]

theorem preserves {g : S.G} (h : det S g = 1) : (A.adj g).Carries P.left P.left := by
  apply P.F.fixes P.duflo _ (A.invariant g)
  rw [A.pfaffian,h,one_smul]

theorem exchange {g : S.G} (h : det S g = -1) :
    (A.adj g).Carries P.left P.right ∧ (A.adj g).Carries P.right P.left := by
  have hk : (A.adj g).ad P.F.w.val = -P.F.w.val := by
    rw [A.pfaffian,h,neg_smul,one_smul]
  refine ⟨fun x ↦ ?_,P.F.switches P.duflo _ (A.invariant g) hk⟩
  have he := P.F.switches P.duflo (P.F.other P.χ) (A.invariant g) hk x
  rwa [Extension.twice] at he

include A in
theorem single (he : S.ideal = P.ideal) (hd : S.sig.kind = .D) (hn : S.rows ≠ [])
    (hw : P.χ P.F.w ≠ 0) : SingleIdeal S := by
  obtain ⟨g,hg⟩ := det_orthogonal hd hn
  exact .pair P.left P.right P.left_max P.right_max (P.different hw) he
    g (A.adj g) (A.exchange hg).1 (A.exchange hg).2

end Action

theorem singular [LocalAssumptions D] (he : S.ideal = P.ideal)
    (hw : P.χ P.F.w = 0) : SingleIdeal S :=
  .maximal P.left P.left_max (by rw [he,P.equal hw])

end Central.Parameters

end BMSZ.Theory
