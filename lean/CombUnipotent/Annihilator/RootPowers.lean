import CombUnipotent.Annihilator.OrbitDifference
import CombUnipotent.Annihilator.VirtualTest

/-! # Recovering individual moments along a lattice -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

open LieAlgebra LieModule
variable (K : D.InvariantForm)
variable [Fintype R.weyl] (μ ν : B.Weight)

variable {Q : R.Lattice} {T : Tensors Q}

theorem lattice_moment (hv : OrbitCharacters T)
    (hc : R.canonical.χ μ = R.canonical.χ ν)
    {d : ℕ} (h : Short (R.orbitDiff μ ν) d) (δ : Q.Q) :
    R.orbitDiff μ ν (B.weightEval (R.dualElement K δ.val) ^ d) = 0 := by
  refine hv.test (fun β ↦ R.orbitDiff μ ν (B.weightEval (R.dualElement K β.val) ^ d))
    (fun w β ↦ R.power_invariant K μ ν d w β.val) ?_ δ
  intro F
  let b := Basis.ofVectorSpace ℂ B.b
  obtain ⟨z,hz⟩ := R.trace_symbol K b (Q := Q) (T.valid F) h
  exact hz.symm.trans (R.orbitDiff_central μ ν hc b z)

end Flag.Roots
end BMSZ.Counting.Continuation.AV
