import CombUnipotent.Symmetric.MarkedConjugation

/-! # Descent of invariant Lie subalgebras -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan.Conjugation
open Complexification

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra ℝ L] [IsScalarTower ℝ ℂ L]
  (σ : Conjugation L) (H : LieSubalgebra ℂ L)

def intersection : LieSubalgebra ℝ σ.fixed where
  carrier := {x | x.val ∈ H}
  zero_mem' := H.zero_mem
  add_mem' := fun h k ↦ H.add_mem h k
  smul_mem' c x h := by
    change c • x.val ∈ H
    rw [← IsScalarTower.algebraMap_smul ℂ]
    exact H.smul_mem _ h
  lie_mem' := fun h k ↦ H.lie_mem h k

theorem mem_intersection (x : σ.fixed) : x ∈ σ.intersection H ↔ x.val ∈ H := Iff.rfl

theorem intersection_complexify (A : LieSubalgebra ℝ σ.fixed) :
    σ.intersection (complexify A) = A :=
  SetLike.ext (real_intersection A σ.isForm)

def Stable : Prop := ∀ a ∈ H, σ.op a ∈ H

theorem complexify_stable (A : LieSubalgebra ℝ σ.fixed) : σ.Stable (complexify A) := by
  rintro _ ⟨x, y, hx, hy, rfl⟩
  rw [σ.op_mix]
  exact (complexify A).sub_mem ((real_intersection A σ.isForm x).mpr hx)
    ((complexify A).smul_mem _ ((real_intersection A σ.isForm y).mpr hy))

theorem complexify_intersection_iff :
    complexify (σ.intersection H) = H ↔ σ.Stable H := by
  constructor
  · intro e
    exact e ▸ σ.complexify_stable (σ.intersection H)
  · intro hs
    apply le_antisymm
    · rintro _ ⟨x, y, hx, hy, rfl⟩
      exact H.add_mem hx (H.smul_mem _ hy)
    · intro a ha
      exact ⟨⟨_, σ.first_fixed a⟩, ⟨_, σ.second_fixed a⟩,
        H.smul_mem _ (H.add_mem ha (hs _ ha)),
        H.smul_mem _ (H.smul_mem _ (H.sub_mem (hs _ ha) ha)), σ.decompose a⟩

theorem intersection_cartan (hs : σ.Stable H) :
    (σ.intersection H).IsCartanSubalgebra ↔ H.IsCartanSubalgebra := by
  rw [cartan_iff _ σ.isForm, (σ.complexify_intersection_iff H).mpr hs]

end BMSZ.Counting.Symmetric.Marked.Cartan.Conjugation
