import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import CombUnipotent.Unitary.WittFrame

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Covariant Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The signature frame respects the complex scalar action. -/
theorem frame_scale (c : ℂ) (x : WittVec m g) :
    frameMap m g (c • x) = c • frameMap m g x := by
  funext i
  change frameMap m g (c • x) i = c * frameMap m g x i
  rcases i with i | i
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
      dsimp [frameMap, inSignature, enlarged, Sum.elim, framePlus, frameMinus] <;>
      simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;>
      ring
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
      dsimp [frameMap, inSignature, enlarged, Sum.elim, framePlus, frameMinus] <;>
      simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;>
      ring

end BMSZ.TypeA.Induction.Hermitian
