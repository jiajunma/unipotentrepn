import CombUnipotent.Analysis.IntegralFockBlockSum
import CombUnipotent.Analysis.IntegralTenDiagram

/-! # One set of block embeddings for all intermediate signatures -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
open Heisenberg RootDensity Symplectic Symplectic.Two Positive.ClassicalRoots OrthogonalSum

variable {A U R : ClassicalGroup} {S : ClassicalGroup}

structure System (A U R : ClassicalGroup) where
  source : A.CoverData
  target : U.CoverData
  large : R.CoverData
  signature : ActualExtension.Ambient A.sig U.sig R.sig
  space : OrthogonalSum R.space A.space U.space
  j : A.G →* R.G
  ι : U.G →* R.G
  cont_j : Continuous j
  cont_ι : Continuous ι
  inj_j : Function.Injective j
  inj_ι : Function.Injective ι
  commute : ∀ g y, Commute (j g) (ι y)
  diagonal : ∀ g y, space.Diagonal (R.native.defining.data.rep (j g * ι y))
    (A.native.defining.data.rep g) (U.native.defining.data.rep y)

theorem System.from_sum (a : A.CoverData) (u : U.CoverData) (r : R.CoverData)
    (h : ActualExtension.Ambient A.sig U.sig R.sig) (d : OrthogonalSum R.space A.space U.space) :
    ∃ B : System A U R, B.space = d := by
  obtain ⟨j,ι,hj,hι,hi,he,hc,hd⟩ := inclusions h a u r d
  exact ⟨⟨a,u,r,h,d,j,ι,hj,hι,hi,he,hc,hd⟩,rfl⟩

theorem System.nonempty (a : A.CoverData) (u : U.CoverData) (r : R.CoverData)
    (h : ActualExtension.Ambient A.sig U.sig R.sig) : Nonempty (System A U R) := by
  obtain ⟨d⟩ := sum h
  exact ⟨(System.from_sum a u r h d).choose⟩

variable (B : System A U R) (s : S.CoverData)
  (ha : A.sig.kind = S.sig.kind.dual) (hu : U.sig.kind = S.sig.kind.dual)

include B s ha hu in
theorem System.with_first {l : ℕ} {P : Oscillator (S.G × A.G) l}
    (D : DualPair S.native.defining A.native.defining P)
    (e : Normalized P s.standard.line B.source.standard.line) :
    ∃ (m n : ℕ) (d : Diagram S A U R l m n), d.first = P ∧ d.j = B.j ∧ d.ι = B.ι ∧
      d.space = B.space ∧ Fock.Data d.D ∧ Fock.Data d.D' ∧ Fock.Data d.D₀ := by
  have ht := Fock.Matching.symm (S := S.sig) (T := U.sig) (Or.inl hu)
  have hr := Fock.matching_ambient B.signature ha hu
  obtain ⟨m,C,⟨D'⟩,e'⟩ := B.target.oscillator s ht
  obtain ⟨n,O,⟨D₀⟩,e₀⟩ := B.large.oscillator s hr
  exact ⟨m,n,⟨P,C,O,D,D',D₀,ha,hu,(mp B.signature).1,B.space,B.j,B.ι,B.diagonal,
    fun _ ↦ ⟨B.inj_j,B.inj_ι⟩⟩,rfl,rfl,rfl,rfl,
    (Fock.canonical_iff D s.standard B.source.standard (Or.inl ha)).mp e,
    (Fock.canonical_iff D' B.target.standard s.standard ht).mp e',
    (Fock.canonical_iff D₀ B.large.standard s.standard hr).mp e₀⟩

include B s ha hu in
theorem System.diagram :
    ∃ (l m n : ℕ) (d : Diagram S A U R l m n), d.j = B.j ∧ d.ι = B.ι ∧
      d.space = B.space ∧ Fock.Data d.D ∧ Fock.Data d.D' ∧ Fock.Data d.D₀ := by
  obtain ⟨l,P,⟨D⟩,e⟩ := s.oscillator B.source (Or.inl ha)
  obtain ⟨m,n,d,_,h⟩ := B.with_first s ha hu D e
  exact ⟨l,m,n,d,h⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
