import CombUnipotent.Analytic.ChainSpace

/-! # Length multiplicities and the sign on each Jordan string -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- On strings of length i+1 the scalar is the parity of i. -/
def chainSign (H : ℕ → Submodule ℂ V) (m : ℕ) : Module.End ℂ (ChainSpace H m) where
  toFun x i := (-1 : ℂ) ^ i.val • x i
  map_add' x y := funext fun i ↦ smul_add _ (x i) (y i)
  map_smul' a x := funext fun i ↦ smul_comm _ a (x i)

variable [FiniteDimensional ℂ V]

/-- Multiplicity of length i+1, without a chosen partition. -/
def chainCount (T : Module.End ℂ V) (i : ℕ) : ℕ :=
  column T i - column T (i + 1)

/-- Every occurring length has the prescribed sign. -/
def chainUniform (T : Module.End ℂ V) (s : ℂ) : Prop :=
  ∀ i, 0 < chainCount T i → (-1 : ℂ) ^ i = s

/-- Count the dimensions of the rows that carry the specified sign. -/
def chainSignSize (T : Module.End ℂ V) (s : ℂ) : ℕ :=
  ∑ i ∈ Finset.range (finrank ℂ V),
    if (-1 : ℂ) ^ i = s then (i + 1) * chainCount T i else 0

end BMSZ.Counting.Analytic
