import CombUnipotent.Cayley.Metric
import CombUnipotent.Cayley.Triple

/-! # Realization of the compatible triple on every multiplicity string -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Block
open StringSpace

variable {n : ℕ}

variable (D : ClassicalSpace V)

theorem antineutral (x : Fin (n+1) → V) :
    L D n (neutral n x) = -neutral n (L D n x) := by
  ext i
  simp [apply_L,neutral_apply,twice_rev,smul_comm (coef i)]

theorem exchange (x : Fin (n+1) → V) :
    L D n (shift n x) = -lowering n (L D n x) := by
  ext i
  cases i using Fin.cases
  · simp [apply_L]
  · simp [apply_L,coef_succ,Fin.rev_succ,Fin.rev_castSucc,smul_smul]

theorem exchange' (x : Fin (n+1) → V) :
    L D n (lowering n x) = -shift n (L D n x) := by
  ext i
  cases i using Fin.lastCases
  · simp [apply_L]
  · simp [apply_L,coef_succ,Fin.rev_succ,Fin.rev_castSucc,smul_smul,factor_rev,mul_comm]

def standard (n : ℕ) : Normal (metric D n) where
  H := neutral n
  E := shift n
  F := lowering n
  ef := LinearMap.ext ef
  he := LinearMap.ext he
  hf := LinearMap.ext hf
  h := ⟨(neutral_real D n).skew,(neutral_real D n).real⟩
  e := ⟨(element D n).skew,(element D n).real⟩
  f := ⟨(lowering_real D n).skew,(lowering_real D n).real⟩
  lh := antineutral D
  le := exchange D
  lf := exchange' D

end Block

end BMSZ.Cayley
