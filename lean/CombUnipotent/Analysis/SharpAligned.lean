import CombUnipotent.Analysis.CompactVacuumScalarInput
import CombUnipotent.Analysis.SharpPhase
import CombUnipotent.Analysis.SharpGreatest

/-! # Sufficient phase conditions along the integration variable -/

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

open Symplectic.Two
variable (cS : S.CoverData) (cA : A.CoverData)
  (hN : Normalized B cS.standard.line cA.standard.line)

def Inactive (S T : Signature) := exponent T.kind (imbalance S) = 0

theorem inactive {S T : Signature} (h : S.p = S.q ∨ ¬ unitaryGrade T.kind) :
    Inactive S T :=
  h.elim (exponent_balanced _) exponent_zero

include P hN in
theorem aligned {φ : A.G → ℂ} (hv : Inactive S.sig A.sig)
    (hφ : ∀ g, φ g = (‖φ g‖ : ℂ)) : Aligned B φ := by
  intro g
  obtain ⟨u,hu,t,rfl,ht⟩ := axis_factor cS.standard g
  have h₁ := (rotates hN hu (Kernel.compact _).one_mem).norm
  refine ⟨B.vacuum (u,1),h₁,?_⟩
  intro y
  obtain ⟨v,hv',r,rfl,hr⟩ := axis_factor cA.standard y
  have he : B.vacuum (u,1) = zeta cS.standard.line cA.standard.line u v := by
    rw [hN.value hu (Kernel.compact _).one_mem,zeta,zeta]
    unfold Inactive at hv
    rw [hv,zpow_zero,zpow_zero]
  rw [slice,norm_mul,Complex.ofReal_mul,he,← mul_assoc (zeta _ _ u v),← phase P hN hu hv' ht hr,
    ← hφ]

include P hN in
theorem aligned_unit (hv : Inactive S.sig A.sig) : Aligned B (fun _ ↦ 1) :=
  aligned P cS cA hN hv (fun _ ↦ by simp)

include P h in
theorem aligned_standard (d : Fock.ScalarInput P) (cS : S.CoverData) (cA : A.CoverData)
    (hv : S.sig.p = S.sig.q ∨ ¬ unitaryGrade A.sig.kind) :
    Aligned B (fun _ ↦ 1) :=
  aligned_unit P cS cA (d.normalized cS.standard cA.standard (Or.inl h)) (inactive hv)

end BMSZ.Analysis.Sharp
