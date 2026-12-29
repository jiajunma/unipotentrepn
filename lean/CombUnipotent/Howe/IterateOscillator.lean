import CombUnipotent.Howe.IterateAgreement

/-!
# A unitary change of the normalized oscillator

The isometry of the Schwartz models acts on the second variable
of the bilinear oscillator coefficient by its conjugate.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

open Theory.GoodIntegral.OscillatorChoice
attribute [local instance] ClassicalGroup.locally
variable {S A : ClassicalGroup} {Q R : SchrödingerPair S A}

structure OscillatorMatch (Q R : SchrödingerPair S A) where
  e : Model Q.dim ≃L[ℂ] Model R.dim
  vacuum : e (Vacuum.vector Q.dim) = Vacuum.vector R.dim
  equivariant : ∀ g u, e ((Q.ω.atPoint g).op u) = (R.ω.atPoint g).op (e u)
  isometry : ∀ u v, Heisenberg.pairing (e u) (e v) = Heisenberg.pairing u v

theorem standard_isometry (B C : Standard S A) (h : Two.Fock.Matching S.sig A.sig) :
    ∃ e : Model B.l ≃L[ℂ] Model C.l, e (Vacuum.vector B.l) = Vacuum.vector C.l ∧
      (∀ g u, e ((B.Ω.atPoint g).op u) = (C.Ω.atPoint g).op (e u)) ∧
      ∀ u v, Heisenberg.pairing (e u) (e v) = Heisenberg.pairing u v := by
  have hdim := B.degree.trans C.degree.symm
  have he : B.l = C.l := by omega
  obtain ⟨l,Ω,d,s,a,hp⟩ := B
  obtain ⟨m,Ψ,d',s',a',hq⟩ := C
  change l = m at he
  subst m
  let M := S.native.motion A.native (ClassicalRoots.Native.Extension.matching_copies h) d.basis
  obtain ⟨T,hT,ht⟩ := M.equivalent S.onto A.onto s.standard.line a.standard.line d d' hp hq
  exact ⟨T.op,hT,ht,T.iso⟩

theorem oscillator_match (Q R : SchrödingerPair S A) : Nonempty (OscillatorMatch Q R) := by
  obtain ⟨e,hv,ht,hi⟩ := standard_isometry Q.standard R.standard (.inl Q.dual)
  exact ⟨e,hv,ht,hi⟩

namespace OscillatorMatch

variable (T : OscillatorMatch Q R)

def symm : OscillatorMatch R Q where
  e := T.e.symm
  vacuum := T.e.symm_apply_eq.mpr T.vacuum.symm
  equivariant := by
    intro g u
    apply T.e.injective
    rw [T.e.apply_symm_apply,T.equivariant,T.e.apply_symm_apply]
  isometry := by
    intro u v
    rw [← T.isometry (T.e.symm u) (T.e.symm v),T.e.apply_symm_apply,T.e.apply_symm_apply]

theorem coefficient (g : S.G × A.G) (u : Model Q.dim) (v : Model R.dim) :
    R.ω.coeff g (T.e u) v = Q.ω.coeff g u (bar (T.e.symm (bar v))) := by
  change Heisenberg.pairing ((R.ω.atPoint g).op (T.e u)) (bar v) =
    Heisenberg.pairing ((Q.ω.atPoint g).op u) (bar (bar (T.e.symm (bar v))))
  rw [bar_bar,← T.equivariant,← T.isometry ((Q.ω.atPoint g).op u) _,T.e.apply_symm_apply]

end OscillatorMatch

end BMSZ.Howe.SmoothTower
