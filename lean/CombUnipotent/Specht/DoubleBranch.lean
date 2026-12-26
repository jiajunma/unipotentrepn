import CombUnipotent.Specht.DoubleWeights
import CombUnipotent.CountingProof.CartanInvariants

/-! # Determination of the split constituent by the Cartan stabilizer -/

noncomputable section

namespace BMSZ.Counting.Diagonal
open Equiv SignedPerm Paired OAI.Saxl Finset
open scoped Classical
variable {n : ℕ} {P : YoungDiagram} (t : Tableau n P)

variable {t} {x : Letters n → ℤ} (M : Metric (spechtRep t))

def weightEquiv (h : Weight t x) :
    rowFixed t ≃ₗ[ℂ] Metric.fixed (spechtRep t) x where
  toFun F := ⟨_,row_to_fixed h F.prop⟩
  invFun F := ⟨_,fixed_to_row h F.prop⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv _ := Subtype.ext (sign_twice x _)
  right_inv _ := Subtype.ext (sign_twice x _)

theorem fixed_le (h : Weight t x) :
    Metric.fixed (spechtRep t) x ≤ M.part (parity (signOf x)) := by
  intro F hf
  have he := M.part_action (exchange_positive M (fixed_to_row h hf)) (signOf x)
  change act t (signOf x) (act t (signOf x) F) ∈ M.part _ at he
  rwa [sign_twice,mul_one] at he

theorem choose_branch (h : Weight t x) :
    M.stabilizerMult h.nonzero (parity (signOf x)) = 1 ∧
    M.stabilizerMult h.nonzero (-parity (signOf x)) = 0 := by
  have hd : Disjoint (Metric.fixed (spechtRep t) x) (M.part (-parity (signOf x))) := by
    refine Submodule.disjoint_def.mpr fun F hf hg ↦ ?_
    exact M.part_neg (left_ne_zero_of_mul_eq_one (parity_sq _)) (fixed_le M h hf) hg
  rw [M.stabilizerMult_eq,M.stabilizerMult_eq,hd.eq_bot,finrank_bot,inf_eq_left.mpr (fixed_le M h)]
  exact ⟨(weightEquiv h).finrank_eq.symm.trans (row_dimension t),rfl⟩

/-- The two signs on W_lambda cancel after the twist in Proposition
8.3. Exactly one of the two type D constituents can contribute.
Read the eta multiplicity of that constituent using the fixed flag. -/
theorem match_8_4 (h : Weight t x) :
    let a := parity (signOf x)
    M.stabilizerMult h.nonzero a = 1 ∧
    M.stabilizerMult h.nonzero (-a) = 0 ∧
    M.orientedMultiplicity a = if branch (2*n) (negatives x) = .I then 1 else 0 := by
  let := specht_irreducible t
  exact ⟨(choose_branch M h).1,(choose_branch M h).2,by
    simpa only [Fintype.card_fin] using M.weight_multiplicity x⟩

theorem match_8_5 (h : Weight t x) (hp : ∀ i, 0 < x i) :
    M.stabilizerMult h.nonzero 1 = 1 ∧
    M.orientedMultiplicity 1 = if n % 2 = 0 then 1 else 0 := by
  let := specht_irreducible t
  have hs : parity (signOf x) = 1 := by simp [parity_apply,signOf,fun i ↦ (hp i).not_gt]
  have ha := (choose_branch M h).1
  have hb := M.all_positive hp
  rw [hs] at ha
  rw [hs,Fintype.card_fin] at hb
  exact ⟨ha,hb⟩

end BMSZ.Counting.Diagonal
