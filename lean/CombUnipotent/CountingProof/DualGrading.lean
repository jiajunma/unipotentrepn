import CombUnipotent.CountingProof.DualRows

/-! # The adjoint grading on the dual Lie algebra

For a common parity of neutral weights every adjoint eigenvalue
is even. In the full linear Lie algebra all weight differences
occur on rank-one operators.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit Diagonal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

/-- Every eigenvalue of the adjoint action of the neutral element
on the actual dual Lie algebra is an even integer. -/
def EvenGrading (A : Triple D) : Prop :=
  ∀ (z : ℂ) (T : lie D), T ≠ 0 → ⁅A.H, T⁆ = z • T → ∃ m : ℤ, z = 2 * (m : ℂ)

variable {I : Type} [Finite I] {A : Triple D}
  (e : V ≃ₗ[ℂ] (I → ℂ)) (b : Basis I ℂ V) (w : I → ℤ)
  (he : ∀ x i, e (A.H.val x) i = (w i : ℂ) • e x i)
  (hb : ∀ i, A.H.val (b i) = (w i : ℂ) • b i)

include he hb in
theorem even_of_weights (hp : ∀ i j, w i % 2 = w j % 2) : EvenGrading A := by
  intro z T ht hz
  have hn : ∃ i j, e (T.val (b j)) i ≠ 0 := by
    by_contra! h
    apply ht
    apply Subtype.ext
    apply b.ext
    intro j
    change T.val (b j) = 0
    apply e.injective
    rw [map_zero]
    exact funext fun i ↦ h i j
  obtain ⟨i, j, hij⟩ := hn
  have hv : A.H.val (T.val (b j)) - T.val (A.H.val (b j)) = z • T.val (b j) :=
    DFunLike.congr_fun (congrArg Subtype.val hz) (b j)
  have hc := congrFun (congrArg e hv) i
  rw [map_sub, Pi.sub_apply, he, hb, map_smul, map_smul, map_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← sub_mul] at hc
  have hdiff : w i - w j = 2 * ((w i - w j) / 2) := by have := hp i j; omega
  exact ⟨(w i - w j) / 2, (mul_right_cancel₀ hij hc.symm).trans (by exact_mod_cast hdiff)⟩

include he hb in
theorem weights_of_even_linear (hl : formKind f = .linear) (ha : EvenGrading A) :
    ∀ i j, w i % 2 = w j % 2 := by
  classical
  intro i j
  let T : Module.End ℂ V := ((LinearMap.proj j).comp e.toLinearMap).smulRight (b i)
  have applyT (x : V) : T x = e x j • b i := rfl
  have ht : T ∈ lie D := by rw [lie_linear D hl]; trivial
  let X : lie D := ⟨T, ht⟩
  have hn : X ≠ 0 := by
    intro hx
    have hv : T (e.symm (Pi.single j 1)) = 0 :=
      DFunLike.congr_fun (congrArg Subtype.val hx) _
    rw [applyT, e.apply_symm_apply, Pi.single_eq_same, one_smul] at hv
    exact b.ne_zero i hv
  have hz : ⁅A.H, X⁆ = ((w i : ℂ) - (w j : ℂ)) • X := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change A.H.val (T v) - T (A.H.val v) = ((w i : ℂ) - w j) • T v
    rw [applyT, applyT, map_smul, hb, he, sub_smul, smul_comm (e v j) (w i : ℂ), smul_assoc]
  obtain ⟨m, hm⟩ := ha _ X hn hz
  have hdiff : w i - w j = 2 * m := by exact_mod_cast hm
  omega

theorem even_of_cells (A : Triple D) (h : Rows A.E xs)
    (hp : ∀ i j : ↥(diagram xs h.sorted).cells, stringWeight i % 2 = stringWeight j % 2) :
    EvenGrading A := by
  obtain ⟨e, he⟩ := Neutral.neutral_coordinates (operators A) h.sorted h.columns
  obtain ⟨b, hb⟩ := rows_basis A h
  exact even_of_weights e b stringWeight he hb hp

theorem cells_of_even_linear (A : Triple D) (h : Rows A.E xs) (hl : formKind f = .linear)
    (ha : EvenGrading A) :
    ∀ i j : ↥(diagram xs h.sorted).cells, stringWeight i % 2 = stringWeight j % 2 := by
  obtain ⟨e, he⟩ := Neutral.neutral_coordinates (operators A) h.sorted h.columns
  obtain ⟨b, hb⟩ := rows_basis A h
  exact weights_of_even_linear e b stringWeight he hb hl ha

end BMSZ.Counting.DualGroup
