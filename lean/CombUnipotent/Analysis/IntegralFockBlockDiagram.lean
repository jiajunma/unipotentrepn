import CombUnipotent.Analysis.IntegralFockBlockSystem
import CombUnipotent.Analysis.IntegralTenDouble

/-! # Admissible normalized diagrams, including the fixed-first-oscillator variant -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
open Heisenberg RootDensity Symplectic Symplectic.Two Positive.ClassicalRoots OrthogonalSum

variable {A U R : ClassicalGroup} {S : ClassicalGroup} {l m n : ℕ}

structure StandardDiagram (d : Diagram S A U R l m n) : Prop where
  middle : S.CoverData
  source : A.CoverData
  target : U.CoverData
  large : R.CoverData
  first : Fock.Data d.D
  last : Fock.Data d.D'
  ambient : Fock.Data d.D₀

variable {d : Diagram S A U R l m n}

def StandardDiagram.normalization (p : StandardDiagram d) : Normalization d.data d.j d.ι :=
  Normalization.ofFock d.src d.tgt p.middle.standard p.source.standard p.target.standard
    p.large.standard d.blocks p.first p.last p.ambient

theorem standard_iff (s : S.CoverData) (a : A.CoverData) (u : U.CoverData) (r : R.CoverData) :
    StandardDiagram d ↔ Normalized d.first s.standard.line a.standard.line ∧
      Normalized d.second u.standard.line s.standard.line ∧
      Normalized d.ambient r.standard.line s.standard.line := by
  rw [Fock.canonical_iff d.D s.standard a.standard (Or.inl d.src),
    Fock.canonical_iff d.D' u.standard s.standard (Fock.Matching.symm (Or.inl d.tgt)),
    Fock.canonical_iff d.D₀ r.standard s.standard (Fock.matching_ambient d.signature d.src d.tgt)]
  exact ⟨fun p ↦ ⟨p.first,p.last,p.ambient⟩,fun ⟨e,f,g⟩ ↦ ⟨s,a,u,r,e,f,g⟩⟩

variable (B : System A U R) (s : S.CoverData)
  (ha : A.sig.kind = S.sig.kind.dual) (hu : U.sig.kind = S.sig.kind.dual)

include B s ha hu in
theorem System.prescribe {P : Oscillator (S.G × A.G) l} :
    Nonempty (DualPair S.native.defining A.native.defining P) ∧
      Normalized P s.standard.line B.source.standard.line ↔
    ∃ (m n : ℕ) (d : Diagram S A U R l m n),
      d.first = P ∧ d.j = B.j ∧ d.ι = B.ι ∧ d.space = B.space ∧ StandardDiagram d := by
  constructor
  · rintro ⟨⟨D⟩,h⟩
    obtain ⟨m,n,d,hp,hj,hi,he,a,b,c⟩ := B.with_first s ha hu D h
    exact ⟨m,n,d,hp,hj,hi,he,s,B.source,B.target,B.large,a,b,c⟩
  rintro ⟨m,n,d,rfl,_,_,_,hd⟩
  exact ⟨⟨d.D⟩,((standard_iff s B.source B.target B.large).mp hd).1⟩

include B s ha hu in
theorem System.standard :
    ∃ (l m n : ℕ) (d : Diagram S A U R l m n),
      d.j = B.j ∧ d.ι = B.ι ∧ d.space = B.space ∧ StandardDiagram d := by
  obtain ⟨l,m,n,d,hj,hi,he,a,b,c⟩ := B.diagram s ha hu
  exact ⟨l,m,n,d,hj,hi,he,s,B.source,B.target,B.large,a,b,c⟩

include s in
theorem exists_iff (a : A.CoverData) (u : U.CoverData) (r : R.CoverData) :
    (∃ (l m n : ℕ) (d : Diagram S A U R l m n), StandardDiagram d ∧
      Continuous d.j ∧ Continuous d.ι ∧ Function.Injective d.j ∧ Function.Injective d.ι ∧
      ∀ g y, Commute (d.j g) (d.ι y)) ↔
      A.sig.kind = S.sig.kind.dual ∧ U.sig.kind = S.sig.kind.dual ∧
        ActualExtension.Ambient A.sig U.sig R.sig := by
  constructor
  · rintro ⟨_,_,_,d,_⟩
    exact ⟨d.src,d.tgt,d.signature⟩
  rintro ⟨ha,hu,h⟩
  obtain ⟨X⟩ := System.nonempty a u r h
  obtain ⟨l,m,n,d,hj,hi,_,hd⟩ := X.standard s ha hu
  refine ⟨l,m,n,d,hd,?_⟩
  rw [hj,hi]
  exact ⟨X.cont_j,X.cont_ι,X.inj_j,X.inj_ι,X.commute⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
