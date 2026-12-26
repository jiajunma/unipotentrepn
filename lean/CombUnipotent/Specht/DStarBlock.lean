import CombUnipotent.Specht.CStarLift
import CombUnipotent.Specht.EvenInduction

/-! # The direct D* induction on paired and unpaired coordinates -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired Roots Source

abbrev dGroup (t a : ℕ) := H (Fin t) × Perm (Fin a)
abbrev dLetters (t a : ℕ) := Doubled (Fin t) ⊕ Fin a
abbrev dSource (t a : ℕ) := (paired t).ordinaryBlock true a

def dMapRaw (t a : ℕ) : dGroup t a →* even (dLetters t a) :=
  (join ((even _).subtype.comp (intoStar (Fin t))) permute).codRestrict _ (by
    rintro ⟨g,x⟩
    rw [mem_even]
    change parity (blocks ((intoStar (Fin t) g).val,permute x)) = 1
    rw [blocks_parity,mem_even.mp (intoStar (Fin t) g).prop,parity_permute,mul_one])

def dMap (t a : ℕ) : (dSource t a).G →* even (dSource t a).K := dMapRaw t a

def dFrame (t a : ℕ) : SignedPerm (dSource t a).K :=
  blocks (alternate (Fin t),(1 : SignedPerm (Fin a)))

theorem dFrame_raw (t a : ℕ) (g : H (Fin t)) (y : Perm (Fin a)) :
    blocks ((intoStar (Fin t) g).val,permute y) =
      blocks (alternate (Fin t),(1 : SignedPerm (Fin a))) * blocks (g.val,permute y) *
        (blocks (alternate (Fin t),(1 : SignedPerm (Fin a))))⁻¹ := by
  rw [intoStar_apply,← map_inv,← map_mul,← map_mul]
  exact congrArg blocks (Prod.ext rfl (by simp))

theorem dFrame_apply (t a : ℕ) (x : (dSource t a).G) :
    (dMap t a x).val = dFrame t a * (dSource t a).incl x * (dFrame t a)⁻¹ := by
  change dGroup t a at x
  obtain ⟨g,y⟩ := x
  exact dFrame_raw t a g y

abbrev dInduction (t a : ℕ) := ind (dMap t a) (characterLine (dSource t a).χ)

theorem dInduction_eq {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (t a : ℕ) (B : Representation ℂ (SignedPerm (dSource t a).K) V) :
    finrank ℂ ((dInduction t a).IntertwiningMap (down B)) =
      inducedMultiplicity (dSource t a).incl (dSource t a).χ B := by
  rw [ind_hom]
  exact conjugate_induction _ B (dFrame t a) _ (dFrame_apply t a)

variable {n : ℕ} (p : Nat.Partition n) (i : Branch)

def branchFactor (n : ℕ) (i : Branch) (m : ℕ) : ℕ :=
  if n = 0 ∨ i = .I ∨ m ≠ 0 then 1 else 0

theorem D_factor {J V W : Type} [Fintype J]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (B : Representation ℂ (SignedPerm J) V) (D : Representation ℂ (even J) W) :
    mixed (chosen p i) B (pairedInduction n) D =
      branchFactor n i (Fintype.card J) * finrank ℂ (D.IntertwiningMap (down B)) := by
  cases isEmpty_or_nonempty J with
  | inl h =>
    rw [mixed_pure,chosen_induced]
    simp [branchFactor]
  | inr h =>
    rw [mixed_product,lifted_induced,branchFactor,ite_eq_left (Or.inr (Or.inr Fintype.card_ne_zero))]

def D_test (t a : ℕ) (P Q : YoungDiagram) :=
  if h : P.card + Q.card = (dSource t a).rank then
    mixed (chosen p i) (label ((dSource t a).chart h) (part P) (part Q))
      (pairedInduction n) (dInduction t a)
  else 0

theorem D_test_eq (t a : ℕ) (P Q : YoungDiagram) :
    D_test p i t a P Q = branchFactor n i (P.card + Q.card) * (dSource t a).mult P Q := by
  unfold D_test Source.mult
  split
  · next h =>
    rw [D_factor,dInduction_eq]
    exact congrArg (fun r ↦ branchFactor n i r * _) h.symm
  · rw [mul_zero]

end BMSZ.Counting.Wreath
