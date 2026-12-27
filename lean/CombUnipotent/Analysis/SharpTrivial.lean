import CombUnipotent.Analysis.SharpAligned

/-! # The trivial source in every exceptional signature -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open SectionTen.InductionStep Symplectic Heisenberg
variable {S A U : ClassicalGroup} {l m : ℕ}
  {B : Oscillator (S.G × A.G) l} {C : Oscillator (U.G × S.G) m}
  (P : DualPair S.native.defining A.native.defining B)
  (h : A.sig.kind = S.sig.kind.dual)

variable (Q : DualPair U.native.defining S.native.defining C)
  (hU : U.sig.kind = S.sig.kind.dual)
open ActualMargins

open QuotientDual Symplectic.Two
attribute [local instance] CompletedTensor.polynormable Two.model_poly

def unitRep (A : ClassicalGroup) : A.G →* (ℂ →L[ℂ] ℂ) := 1

theorem unit_bounded (A : ClassicalGroup) :
    Bounded A.native.geometry A.sig.kind.mult (unitOrder A.sig) A.native.profile
      (unitRep A) (LinearMap.mul ℂ ℂ) := by
  have hm : 0 ≤ A.sig.kind.mult := by
    have h := A.sig.kind.alpha_pos
    unfold Kind.alpha at h
    linarith
  exact ⟨fun _ ↦ 1,normSeminorm ℂ ℂ,normSeminorm ℂ ℂ,fun _ ↦ zero_lt_one,
    (RadialPolynomial.definition_6_5 _ (fun t ↦ (A.native.hc.pos t).le) _).mpr
      ⟨fun _ ↦ 1,trivial_bounded hm A.sig.kind.beta_pos.le A.native.hc,fun _ ↦ le_rfl⟩,
    continuous_norm,continuous_norm,Positive.Rallis.trivial_bound⟩

theorem unit_continuous (A : ClassicalGroup) (z : ℂ) :
    Continuous fun g ↦ unitRep A g z := continuous_const

theorem unit_value (A : ClassicalGroup) :
    (fun g ↦ LinearMap.mul ℂ ℂ (unitRep A g 1) 1) = fun _ ↦ 1 := by
  funext g
  exact one_mul (1:ℂ)

variable {p q : Seminorm ℂ (CompletedTensor ℂ (Model l))} {c : ℝ}
  (I : MatrixIntegral A.dg (coefficients (unitRep A) (LinearMap.mul ℂ ℂ))
    (fun g ↦ B.coeff (1,g)) p q c)
  (d : Fock.OscillatorInput P) (cS : S.CoverData) (cA : A.CoverData)
  (hv : S.sig.p = S.sig.q ∨ ¬ unitaryGrade A.sig.kind)

include P h d cS cA hv in
theorem unit_greatest (hd : 0 < first S.sig A.sig (unitOrder A.sig))
    (hs : 0 < S.sig.rank) (ht : 0 < A.sig.rank) :
    IsGreatest {η | Bounded S.native.geometry S.sig.kind.mult η S.native.profile
      ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form)}
      (Symplectic.corrected S.sig A.sig (unitOrder A.sig)) := by
  apply greatest P h I (unit_continuous A) (unit_bounded A) hd hs ht 1 1
  · rw [unit_value]
    exact (trivial A).2
  · rw [unit_value]
    exact aligned_standard P h d cS cA hv

end BMSZ.Analysis.Sharp
