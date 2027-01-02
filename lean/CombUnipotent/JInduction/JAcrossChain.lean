import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Relation
open scoped Classical MonoidAlgebra
variable {H G V I : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V]

/-- Two nonzero coefficient tests with a right factor give one coset test. -/
theorem integral_label_chain (K : Subgroup G) (j x k : G) (h : K) (ha : j⁻¹ * x ∈ K) (hb : (x * h.val⁻¹)⁻¹ * k ∈ K) : j⁻¹ * k ∈ K := by
  have hmem := K.mul_mem (K.mul_mem ha (K.inv_mem h.property)) hb
  simpa [mul_assoc] using hmem

end BMSZ.Counting.JInduction
