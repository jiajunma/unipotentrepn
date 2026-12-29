import CombUnipotent.CountingProof.DualExponential
import CombUnipotent.CountingProof.DualRows

/-! # Scalar lifts and the weights of the neutral element

The entire lift is scalar exactly when every basis vector has
the prescribed eigenvalue. Apply this before the projection to
the group, so that the sign in the quotient is a single choice.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit Diagonal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

def piI : ℂ := (Real.pi : ℂ) * Complex.I

def principalScalar (n : ℕ) (f : Family) : ℂ :=
  Complex.exp (((1 - (principalParity n f : ℤ) : ℤ) : ℂ) * piI)

theorem scalar_iff {ι : Type*} (u : V ≃ₗ[ℂ] V)
    (b : Basis ι ℂ V) (c : ι → ℂ) (hu : ∀ i, u (b i) = c i • b i) (z : ℂ) :
    (∀ v, u v = z • v) ↔ ∀ i, c i = z := by
  constructor
  · intro hs i
    exact smul_left_injective ℂ (b.ne_zero i) ((hu i).symm.trans (hs (b i)))
  · intro h
    have he : u.toLinearMap = z • LinearMap.id := by
      apply b.ext
      intro i
      change u (b i) = z • b i
      rw [hu, h]
    exact fun v ↦ DFunLike.congr_fun he v

theorem neutral_exp_iff (A : Triple D) (h : Rows A.E xs) (z : ℂ) :
    (∀ v, linearExp (piI • A.H : lie D).val v = z • v) ↔
      ∀ c : ↥(diagram xs h.sorted).cells, Complex.exp ((stringWeight c : ℂ) * piI) = z := by
  obtain ⟨b, hb⟩ := rows_basis A h
  refine scalar_iff _ b (fun c ↦ Complex.exp ((stringWeight c : ℂ) * piI)) ?_ z
  intro c
  apply linearExp_eigen
  change piI • A.H.val (b c) = _
  rw [hb, smul_smul, mul_comm]

theorem principal_scalar (P : Triple D) (hp : Principal P) (v : V) :
    linearExp (piI • P.H : lie D).val v = principalScalar n f • v := by
  refine (neutral_exp_iff P hp (principalScalar n f)).mpr ?_ v
  intro c
  obtain ⟨j, i, rfl⟩ := Neutral.cell_repr (principal_sorted n f) c
  rw [Neutral.cell_weight, principalScalar, piI, principal_exp n f (List.get_mem _ j),
    stringSign_exp]

end BMSZ.Counting.DualGroup
