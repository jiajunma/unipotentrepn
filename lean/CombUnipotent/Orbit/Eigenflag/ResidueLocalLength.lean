import CombUnipotent.Orbit.Eigenflag.CokernelLength
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Length of the residue at the generic prime -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open BMSZ.AC.Orbit

variable {R L M N : Type} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- At its own generic point a reduced component has length one. -/
theorem residue_local_length (p : Ideal R) [p.IsPrime] :
    Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl (R ⧸ p)) = 1 := by
  let A := Localization.AtPrime p
  let u := p.toLocalizedQuotient' A p.primeCompl (Algebra.linearMap R A)
  have := IsLocalization.linearMap_compatibleSMul p.primeCompl
  let e := (IsLocalizedModule.linearEquiv p.primeCompl u
    (LocalizedModule.mkLinearMap p.primeCompl (R ⧸ p))).restrictScalars A
  rw [← e.length_eq]
  change Module.length A (A ⧸ Submodule.localized' A p.primeCompl (Algebra.linearMap R A) p) = 1
  rw [Ideal.localized'_eq_map,Localization.AtPrime.map_eq_maximalIdeal]
  rw [Module.length_eq_one_iff]
  exact isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp
    (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime p)))

end BMSZ.Orbit.Eigenflag
