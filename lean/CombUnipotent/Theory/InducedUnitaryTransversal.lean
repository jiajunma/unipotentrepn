import CombUnipotent.Theory.InducedUnitaryParabolic

/-! # Choosing one compact representative along every left translation orbit -/

noncomputable section

namespace BMSZ.Theory.InducedUnitary
open MeasureTheory
open scoped Classical

namespace Transversal

variable {G : Type} [Group G] (K : Subgroup G)

def orbit (g : G) := {x : G | g * x⁻¹ ∈ K}

theorem same (k : K) (g : G) : orbit K (k.val * g) = orbit K g := by
  ext x
  change (k.val * g) * x⁻¹ ∈ K ↔ g * x⁻¹ ∈ K
  rw [mul_assoc]
  refine ⟨fun h ↦ ?_,K.mul_mem k.prop⟩
  simpa only [inv_mul_cancel_left] using K.mul_mem (K.inv_mem k.prop) h

theorem inhabited (g : G) : (orbit K g).Nonempty :=
  ⟨g,show g * g⁻¹ ∈ K by simp⟩

def base (g : G) : G := (inhabited K g).choose

theorem invariant (k : K) (g : G) : base K (k.val * g) = base K g := by
  unfold base
  generalize_proofs h₁ h₂
  revert h₁
  rw [same]
  exact fun _ ↦ rfl

def part (g : G) : K := ⟨g * (base K g)⁻¹,(inhabited K g).choose_spec⟩

theorem factor (g : G) : (part K g).val * base K g = g :=
  inv_mul_cancel_right _ _

theorem translate (k : K) (g : G) : part K (k.val * g) = k * part K g := by
  apply Subtype.ext
  change (k.val * g) * (base K (k.val * g))⁻¹ = k.val * (g * (base K g)⁻¹)
  rw [invariant,mul_assoc]

end Transversal

end BMSZ.Theory.InducedUnitary
