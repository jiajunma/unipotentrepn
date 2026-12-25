import CombUnipotent.Construction.Parameters
import CombUnipotent.CountingProof.PieriBranching

/-! # Counts in the full-group convention of Construction -/

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind} {z : Signs}

instance (h : DualOrbit xs (root s)) (z : Signs) : Finite (Induced h z) := by
  unfold Induced; split <;> infer_instance

/-- The count in Theorems 2.3 and 2.4, including O rather than SO. -/
def count (xs : DualPart) (s : Kind) (z : Signs) :=
  twists (good xs s) s * Counting.count xs s z .I

def count? (xs : DualPart) (s : Kind) (z : Signs) : Option ℕ :=
  if DualOrbit xs (root s) ∧ Form xs s z then some (count xs s z) else none

theorem count_spec (h : DualOrbit xs (root s)) (z : Signs) :
    count xs s z = Nat.card (Induced h z) := by
  rw [← Nat.card_congr (inducedEquiv h z),Nat.card_prod,Nat.card_fin,
    count,Counting.count_spec h,mul_comm]

theorem count?_spec {n : ℕ} :
    count? xs s z = some n ↔
      ∃ h : DualOrbit xs (root s), Form xs s z ∧ Nat.card (Induced h z) = n := by
  unfold count?
  split
  · next h =>
    rw [Option.some.injEq,count_spec h.1]
    exact ⟨fun he ↦ ⟨h.1,h.2,he⟩,fun ⟨_,_,he⟩ ↦ he⟩
  · next h =>
    exact ⟨fun he ↦ by contradiction,fun ⟨ho,hz,_⟩ ↦ (h ⟨ho,hz⟩).elim⟩

noncomputable def fromPieri (h : DualOrbit xs (root s)) (z : Signs) :
    Pieri.Indices h z .I × Fin (twists (good xs s) s) ≃ Induced h z :=
  (Equiv.prodCongr (Pieri.prop_8_6 h z .I) (Equiv.refl _)).trans (inducedEquiv h z)

theorem count_D (xs : DualPart) (z : Signs) :
    count xs .D z = if ∀ x ∈ xs, x%2 = 0 then Counting.count xs .D z
      else 2 * Counting.count xs .D z := by
  simp [count,twists,very_even_good_empty,good,root]

theorem count_B (xs : DualPart) (z : Signs) :
    count xs .B z = 2 * Counting.count xs .B z := rfl

/-- Reverse the determinant coordinate. The relabeling is transported
from the connected packet by the actual induction equivalence. -/
noncomputable def det (h : DualOrbit xs (root s)) (z : Signs) (x : Induced h z) :
    Induced h z :=
  let e := inducedEquiv h z
  e ((e.symm x).1,(e.symm x).2.rev)

theorem det_involutive (h : DualOrbit xs (root s)) (z : Signs) :
    Function.Involutive (det h z) := by
  intro x
  simp [det]

theorem det_fixed_iff (h : DualOrbit xs (root s)) (z : Signs) (x : Induced h z) :
    det h z x = x ↔ twists (good xs s) s = 1 := by
  rw [det,← Equiv.eq_symm_apply,Prod.ext_iff,and_iff_right rfl,Fin.ext_iff,Fin.val_rev]
  have hle := ((inducedEquiv h z).symm x).2.isLt
  have hh : twists (good xs s) s = 2 ∨ twists (good xs s) s = 1 := by
    unfold twists; split <;> simp
  omega

/-- Proposition 12.1 on the full set of induced parameters. -/
theorem prop_12_1_indices (h : DualOrbit xs (root .D)) (z : Signs) (x : Induced h z) :
    det h z x = x ↔ ∀ k ∈ xs, k%2 = 0 := by
  simp [det_fixed_iff,twists,good,root,very_even_good_empty]

/-- For a nonempty group the same test can be made on the dual orbit. -/
theorem prop_12_1_bv (h : DualOrbit xs (root .D)) (z : Signs) (x : Induced h z) :
    det h z x = x ↔ ∀ i, (diagram (bvFull xs .D) (bvFull_sorted xs h.sorted .D)).rowLen i % 2 = 0 :=
  (prop_12_1_indices h z x).trans (very_even_iff h)

end BMSZ.Construction
