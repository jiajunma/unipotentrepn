import CombUnipotent.Symmetric.MarkedDiagonalGroup
import CombUnipotent.CountingProof.StandardGroups
import CombUnipotent.Orbit.QuaternionicLine

/-!
# The subgroup preserving the numbered lines in real or quaternionic GL

The input is the incidence of J on the basis lines. No scalar normalization
of the basis or prior identification of the diagonal group is assumed.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard Orbit Frame
open scoped ComplexConjugate

variable {n : ℕ} {q : Bool} {V : Type*} [AddCommGroup V] [Module ℂ V]

def LinearFrame (x : Marked n) (X : LinearData q V) (B : Basis (Fin n) ℂ V) : Prop :=
  ∀ i, ∃ c : ℂˣ, X.J (B i) = (c : ℂ) • B (x.partner i)

namespace LinearFrame
variable {x : Marked n} {B : Basis (Fin n) ℂ V}

theorem perfect {X : LinearData true V} (h : x.LinearFrame X B) : x.perfect := by
  intro i hi
  obtain ⟨c, he⟩ := h i
  rw [hi] at he
  exact X.square.independent (B.ne_zero i) c he

variable {X : LinearData q V} (h : x.LinearFrame X B)
include h

theorem diagonal_test (z : Fin n → ℂˣ) (i : Fin n) :
    X.J (diag B z (B i)) = diag B z (X.J (B i)) ↔
      (z (x.partner i) : ℂ) = conj (z i : ℂ) := by
  obtain ⟨c, he⟩ := h i
  rw [diag_apply, map_smulₛₗ, he, map_smul, diag_apply, smul_smul, smul_smul,
    smul_left_inj (B.ne_zero _), mul_comm _ (c : ℂ)]
  exact ⟨fun hh ↦ (mul_left_cancel₀ c.ne_zero hh).symm, fun hh ↦ by rw [hh]⟩

theorem mem_iff (z : Fin n → ℂˣ) : diag B z ∈ X.group ↔ z ∈ x.torus false := by
  constructor
  · intro hz i
    exact (h.diagonal_test z i).mp (hz (B i))
  · intro hz v
    have he : X.J.comp (diag B z).toLinearMap = (diag B z).toLinearMap.comp X.J :=
      B.ext fun i ↦ (h.diagonal_test z i).mpr (hz i)
    exact DFunLike.congr_fun he v

def linearEquiv : x.torus false ≃* lineGroup B X.group.subtype :=
  diagonalEquiv h.mem_iff

theorem linear_apply (z : x.torus false) (i : Fin n) :
    (h.linearEquiv z).val.val (B i) = values z i • B i := diag_apply B z.val i

theorem linear_det (z : x.torus false) :
    (LinearEquiv.det (h.linearEquiv z).val.val : ℂ) = ∏ i, values z i :=
  diag_det B z.val

end LinearFrame

end BMSZ.Counting.Symmetric.Marked
