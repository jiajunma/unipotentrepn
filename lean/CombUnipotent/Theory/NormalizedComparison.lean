import CombUnipotent.Theory.NormalizedOscillator

/-! # Comparing normalized oscillator models independently of the parameter catalog -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Standard
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive
open Analysis.Heisenberg Analysis.Symplectic Module

attribute [local instance] ClassicalGroup.locally
variable {S A : ClassicalGroup}
variable (P Q : Standard S A)

theorem degree : P.l * 2 = finrank ℂ (S.V →ₗ[ℂ] A.V) := by
  have h := P.pair.basis.e.finrank_eq
  change finrank ℂ (CPhase P.l) = finrank ℂ (S.V →ₗ[ℂ] A.V) at h
  simpa only [CPhase,finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using h

theorem equivalent (h : Two.Fock.Matching S.sig A.sig) :
    ∃ T : Model P.l ≃L[ℂ] Model Q.l, T (Vacuum.vector P.l) = Vacuum.vector Q.l ∧
      ∀ g x, T ((P.Ω.atPoint g).op x) = (Q.Ω.atPoint g).op (T x) := by
  have e := P.degree.trans Q.degree.symm
  have he : P.l = Q.l := by omega
  obtain ⟨l,Ω,d,s,a,hp⟩ := P
  obtain ⟨m,Ψ,d',s',a',hq⟩ := Q
  change l = m at he
  subst m
  let M := S.native.motion A.native (ClassicalRoots.Native.Extension.matching_copies h) d.basis
  obtain ⟨T,hT,ht⟩ := M.equivalent S.onto A.onto s.standard.line a.standard.line d d' hp hq
  exact ⟨T.op,hT,ht⟩

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Standard
