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

/-- The signature frame respects addition. -/
theorem frame_add (x y : WittVec m g) :
    frameMap m g (x + y) = frameMap m g x + frameMap m g y := by
  funext i
  change frameMap m g (x + y) i = frameMap m g x i + frameMap m g y i
  cases i with
  | inl i =>
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · dsimp [frameMap, inSignature, enlarged, Sum.elim, framePlus, frameMinus] <;>
          simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Prod.fst_add,
            Prod.snd_add] <;> ring
      · dsimp [frameMap, inSignature, enlarged, Sum.elim, framePlus, frameMinus] <;>
          simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Prod.fst_add,
            Prod.snd_add] <;> ring
  | inr i =>
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · dsimp [frameMap, inSignature, enlarged, Sum.elim, framePlus, frameMinus] <;>
          simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Prod.fst_add,
            Prod.snd_add] <;> ring
      · dsimp [frameMap, inSignature, enlarged, Sum.elim, framePlus, frameMinus] <;>
          simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Prod.fst_add,
            Prod.snd_add] <;> ring

end BMSZ.TypeA.Induction.Hermitian
