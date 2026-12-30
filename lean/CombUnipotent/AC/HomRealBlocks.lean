import CombUnipotent.AC.HomPreserve
import CombUnipotent.AC.HomSignature
import CombUnipotent.Theory.JAMSCompactPart

/-! # Restricting to the full compact subgroup on the two sheets -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open Matrix Module
open scoped Classical
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open Theory.Paper.JAMS.PolarPath
open scoped ComplexConjugate

variable {g : GroupLabel} {n : ℕ}

def positive (g : GroupLabel) : Axis g → Bool :=
  Sum.elim (fun _ ↦ true) (fun _ ↦ false)

theorem compact_metric (k : compactPart g) :
    (projection g (includeCompact g k))ᴴ * projection g (includeCompact g k) = 1 := by
  obtain ⟨u,hu⟩ := k.property.2.1
  change k.val.1.valᴴ * k.val.1.val = 1
  rw [← hu]
  exact u.property.1

theorem compact_inverse (k : compactPart g) :
    (projection g (includeCompact g k))ᴴ = projection g (includeCompact g k)⁻¹ := by
  have h := congrArg (fun a : Sq g ↦ a * projection g (includeCompact g k)⁻¹)
    (compact_metric k)
  rwa [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one,one_mul] at h

theorem compact_conjugate (k : compactPart g) :
    projection g (involution g (includeCompact g k)) =
      (projection g (includeCompact g k)⁻¹)ᵀ := by
  rw [← compact_inverse]
  ext i j
  exact rfl

theorem compact_blocks (k : compactPart g) :
    Respects (positive g) (projection g (includeCompact g k)) := by
  intro i j h
  have ht := opposition_entry (g := g) ((includeCompact g k)⁻¹) j i
  rw [inv_inv,← map_inv (includeCompact g),compact_conjugate,Matrix.transpose_apply,map_inv (includeCompact g),inv_inv] at ht
  have hs : sign j * sign i = -1 := by
    cases i <;> cases j <;> simp [positive,sign] at *
  rw [hs,neg_one_mul] at ht
  linear_combination ht / 2

theorem compact_closed (k : compactPart g) :
    (involution g (includeCompact g k)).val ∈ compactPart g := by
  have h := compact_metric k
  let x := involution g (includeCompact g k)
  have hx : (projection g x)ᴴ * projection g x = 1 := by
    have he : projection g x = (projection g (includeCompact g k)).map (starRingEnd ℂ) := rfl
    have ht (M : Sq g) : (M.map (starRingEnd ℂ))ᴴ = Mᴴ.map (starRingEnd ℂ) := by
      ext i j
      rfl
    rw [he,ht,← Matrix.map_mul,h]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  obtain ⟨l,hl⟩ := in_compact_part x hx
  exact (congrArg Subtype.val hl).symm ▸ l.property

def compactOpposite (g : GroupLabel) : compactPart g →* compactPart g where
  toFun k := ⟨_,compact_closed k⟩
  map_one' := by
    apply Subtype.ext
    change (involution g (includeCompact g 1)).val = _
    rw [map_one,map_one]
    rfl
  map_mul' k l := by
    apply Subtype.ext
    change (involution g (includeCompact g (k * l))).val = _
    rw [map_mul,map_mul]
    rfl

theorem compact_twice (k : compactPart g) :
    compactOpposite g (compactOpposite g k) = k := by
  exact Subtype.ext (congrArg (fun x : group g ↦ x.val) (opposite_twice (includeCompact g k)))

end BMSZ.AC.TypeA.HomCompact
