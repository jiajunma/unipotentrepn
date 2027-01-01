import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDFormula
import CombUnipotent.CountingProof.HOneDDual
import CombUnipotent.CountingProof.HOneExist

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Signed inversion and specialization for every finite Coxeter system. -/
theorem finite_signed_inversion [Fintype W] : ∃ b : W, cs.IsLongest b ∧
    (∀ y t : W, (∑ z : W, lengthSign cs z * canonical cs y (b * z) * canonical cs t z) =
      if y = b * t then lengthSign cs t else 0) ∧
    (∀ y u : W, (∑ x : W, dualColumn cs b u x * atOneColumn cs y x) =
      if y = u then (1 : ℤ) else 0) := by
  obtain ⟨b, hb⟩ := exists_longest cs
  exact ⟨b, hb, canonical_inversion cs hb, dual_column_pairing cs hb⟩

end BMSZ.Counting.Hecke
