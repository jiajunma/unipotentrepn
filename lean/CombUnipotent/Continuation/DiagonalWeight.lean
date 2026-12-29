import CombUnipotent.Continuation.SupportWeight
import CombUnipotent.Continuation.Catalogue

/-! # Diagonal terms for a complex group considered over the reals

An ordinary parabolic sign multiplicity becomes a fixed-space dimension
after twisting. A constituent paired with its contragredient contributes
the square of this dimension. The results use an actual representation
and its character. No exceptional character table is assumed here.
-/

noncomputable section

namespace BMSZ.Counting.Continuation

open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl JInduction
open scoped Classical TensorProduct

namespace Test
variable (P : Test)

/-- The same subgroup with the contragredient action. -/
def contragredient : Test where
  K := P.K
  W := P.W
  φ := P.φ
  rep := FDRep.of P.action.dual

theorem contragredient_trace : P.contragredient.SameTrace P := by
  refine ⟨Equiv.inv P.K, fun (k : P.K) ↦ ?_⟩
  change P.action.dual.character (P.φ k) = P.action.character (P.φ k⁻¹)
  exact (char_dual P.action (P.φ k)).trans (congrArg P.action.character (map_inv P.φ k).symm)

/-- The two factors carry contragredient representations of the same group. -/
def diagonal : Test := P.prod P.contragredient

theorem diagonal_mult : P.diagonal.mult = P.mult ^ 2 := by
  rw [diagonal, mult_prod, P.contragredient_trace.eq, pow_two]

def signTwist (χ : P.W →* ℂ) : Test where
  K := P.K
  W := P.W
  φ := P.φ
  rep := FDRep.of (twist χ P.action)

theorem signTwist_mult (χ : P.W →* ℂ) (hq : ∀ g, χ g * χ g = 1) :
    (P.signTwist χ).mult = inducedMultiplicity P.φ (χ.comp P.φ) P.action := by
  change inducedMultiplicity P.φ 1 (twist χ P.action) = _
  apply Nat.cast_injective (R := ℂ)
  rw [mean_mult,mean_mult]
  refine congrArg mean (funext fun k ↦ ?_)
  have hi : χ (P.φ k⁻¹) = χ (P.φ k) := by
    rw [← one_mul (χ (P.φ k⁻¹)),← hq (P.φ k),mul_assoc,← map_mul χ,← map_mul P.φ,
      mul_inv_cancel,map_one,map_one,mul_one]
  rw [char_twist,MonoidHom.one_apply,mul_one,MonoidHom.comp_apply,hi,mul_comm]

theorem diagonal_sign_mult (χ : P.W →* ℂ) (hq : ∀ g, χ g * χ g = 1) :
    (P.signTwist χ).diagonal.mult = (inducedMultiplicity P.φ (χ.comp P.φ) P.action) ^ 2 := by
  rw [diagonal_mult, signTwist_mult P χ hq]

end Test

variable {G H L C V X B U W : Type} [Group G] [Group H]
  [Finite G] [Finite H] [Fintype L] [Fintype C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ X]
  {S : Resolution G L} {A : L → Prop} {φ : H →* G}
  [Fintype {l // Active S A φ l}]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G X}

/-- One identified constituent suffices. No knowledge of other weights
or even of the total number of irreducible classes is required. -/
theorem diagonal_excess (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W)
    (h : D.Compatible) {l : L} (ha : A l) (hm : S.mult ρ l ≠ 0)
    (P : Test) (ht : (standard S φ l).SameTrace P.diagonal) :
    (∑ v : {l // Active S A φ l}, S.mult ρ v.val) + (P.mult ^ 2 - 1) ≤ Nat.card U := by
  have he : weight S φ l = P.mult ^ 2 := ht.eq.trans P.diagonal_mult
  rw [count_with_supportLoss D e h]
  apply Nat.add_le_add_left
  by_cases hn : weight S φ l = 0
  · rw [← he, hn]
    exact Nat.zero_le _
  rw [← he]
  exact le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm))
    (supportLoss_ge (S.mult ρ) (l := l) ⟨ha,hn⟩)

/-- The hypothesis compares the diagonal restriction with the sign twist
of the input in the parabolic character table. -/
theorem diagonal_sign_excess (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W)
    (h : D.Compatible) {l : L} (ha : A l) (hm : S.mult ρ l ≠ 0)
    (P : Test) (χ : P.W →* ℂ) (hq : ∀ g, χ g * χ g = 1)
    (ht : (standard S φ l).SameTrace (P.signTwist χ).diagonal) :
    (∑ v : {l // Active S A φ l}, S.mult ρ v.val) +
      ((inducedMultiplicity P.φ (χ.comp P.φ) P.action) ^ 2 - 1) ≤ Nat.card U := by
  rw [← P.signTwist_mult χ hq]
  exact diagonal_excess D e h ha hm _ ht

end BMSZ.Counting.Continuation
