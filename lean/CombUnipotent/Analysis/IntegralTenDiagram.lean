import CombUnipotent.Analysis.CompactVacuumScalarInput
import CombUnipotent.Analysis.IntegralTenSumSignature

/-! # The three oscillator actions in the doubling argument -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
open Symplectic.Two ActualMargins
namespace ClassicalGroup

structure Diagram (S A U R : ClassicalGroup) (l m n : ℕ) where
  first : Oscillator (S.G × A.G) l
  second : Oscillator (U.G × S.G) m
  ambient : Oscillator (R.G × S.G) n
  D : DualPair S.native.defining A.native.defining first
  D' : DualPair U.native.defining S.native.defining second
  D₀ : DualPair R.native.defining S.native.defining ambient
  src : A.sig.kind = S.sig.kind.dual
  tgt : U.sig.kind = S.sig.kind.dual
  mp : R.sig.kind = .M ↔ A.sig.kind = .M
  space : OrthogonalSum R.space A.space U.space
  j : A.G →* R.G
  ι : U.G →* R.G
  diagonal : ∀ g y, space.Diagonal (R.native.defining.data.rep (j g * ι y))
    (A.native.defining.data.rep g) (U.native.defining.data.rep y)
  genuine : A.sig.kind = .M → Function.Injective j ∧ Function.Injective ι

variable {A S U R : ClassicalGroup} {l m n : ℕ}
namespace Diagram
variable (d : Diagram S A U R l m n)

def blocks : Blocks A.native.defining U.native.defining R.native.defining d.j d.ι :=
  ⟨A.onto,U.onto,d.space,d.diagonal,d.genuine⟩

include d in
theorem signature : ActualExtension.Ambient A.sig U.sig R.sig := by
  have h₁ : R.space.d = A.space.d := d.D₀.howe.symm.d_eq.trans d.D.howe.d_eq.symm
  have h₂ : R.space.d = U.space.d := d.D₀.howe.symm.d_eq.trans d.D'.howe.symm.d_eq.symm
  have h₃ : R.space.ε = A.space.ε := d.D₀.howe.symm.ε_eq.trans d.D.howe.ε_eq.symm
  have hu : U.sig.kind = A.sig.kind := d.tgt.trans d.src.symm
  obtain ⟨hp,hq⟩ := sum_signature (R := R) (A := A) (U := U) d.space h₁ h₂
  refine ⟨hp,hq,?_⟩
  rcases compatible_kind (R := R) (A := A) h₃ h₁ d.mp with h | h
  · exact Or.inl ⟨h.1,h.2,by unfold ActualExtension.orth; rw [hu]; exact h.2⟩
  · exact Or.inr ⟨h,h.trans hu.symm⟩

def data :
    Realization d.first d.second d.ambient S.dg A.dg S.sig A.sig U.sig R.sig
      S.native.coord A.native.coord U.native.coord R.native.coord
      S.native.profile A.native.profile R.native.profile :=
  ⟨_,_,_,_,d.D,d.D',d.D₀,d.signature,S.native.haar S.dg,A.native.haar A.dg,
    S.continuous.measurable,A.continuous.measurable,S.native.hc,A.native.hc,R.native.hc⟩

structure Phases (d : Diagram S A U R l m n) : Prop where
  middle : CoverData S
  source : CoverData A
  target : CoverData U
  large : CoverData R
  first : Fock.ScalarInput d.D
  second : Fock.ScalarInput d.D'
  ambient : Fock.ScalarInput d.D₀

def normalization (p : d.Phases) : Normalization d.data d.j d.ι :=
  Normalization.ofFock d.src d.tgt p.middle.standard p.source.standard p.target.standard
    p.large.standard d.blocks (p.first.data p.middle.standard p.source.standard)
    (p.second.data p.target.standard p.middle.standard)
    (p.ambient.data p.large.standard p.middle.standard)

end Diagram

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen
