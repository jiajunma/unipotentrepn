import CombUnipotent.Theory.SiegelFrobeniusSmooth

/-! # The Siegel distribution and the compact restriction of its orbit -/

noncomputable section

namespace BMSZ.Theory.SiegelFrobenius
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {χ : UnitaryCharacter R.G} {P : Subgroup R.G} {α : P →* ℂ}

/-- A single test functional in the Schrödinger model. Only the source
invariance and the action on the stabilizer are specified. -/
structure Distribution (d : ClassicalGroup.Diagram S A U R l m n)
    (χ : UnitaryCharacter R.G) {P : Subgroup R.G} (α : P →* ℂ) where
  eval : Model n →L[ℂ] ℂ
  detects : eval (Vacuum.vector n) ≠ 0
  invariant : ∀ h v, eval (Symplectic.source d.ambient h v) = eval v
  stabilizer : ∀ t : P, ∀ v, eval (twisted d χ t.val v) = α t * eval v

namespace Distribution
variable (T : Distribution d χ α)

def values : Model n →ₗ[ℂ] C(R.native.K,ℂ) where
  toFun v := ⟨fun a ↦ T.eval (twisted d χ a.val v),
    T.eval.continuous.comp ((strong d χ v).comp continuous_subtypeVal)⟩
  map_add' v w := ContinuousMap.ext fun a ↦ by
    change T.eval (twisted d χ a.val (v+w)) = _ + _
    rw [map_add,map_add]
    rfl
  map_smul' c v := ContinuousMap.ext fun a ↦ by
    change T.eval (twisted d χ a.val (c • v)) = c • _
    rw [map_smul,map_smul]
    rfl

theorem value (v : Model n) (a : R.native.K) :
    T.values v a = T.eval (twisted d χ a.val v) := rfl

theorem one (v : Model n) : T.values v 1 = T.eval v := by
  rw [value,Subgroup.coe_one,map_one]
  rfl

theorem transform (v : Model n) (a : R.native.K) (t : P.comap R.native.K.subtype) :
    T.values v (t.val*a) = Extension.restriction R.native.K.subtype α t * T.values v a := by
  rw [value,value,Subgroup.coe_mul,map_mul]
  exact T.stabilizer ⟨_,t.prop⟩ _

end Distribution

end BMSZ.Theory.SiegelFrobenius
