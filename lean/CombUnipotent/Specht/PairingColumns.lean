import CombUnipotent.Specht.PairingAction

/-! # Pairing adjacent cells of even rows -/

noncomputable section

namespace BMSZ.Counting.Matching
open Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Equiv

def partner (j : ℕ) := if j % 2 = 0 then j+1 else j-1

theorem partner_partner (j) : partner (partner j) = j := by
  unfold partner
  split_ifs <;> omega

theorem partner_color (j) : partner j % 2 = 0 ↔ ¬ j % 2 = 0 := by
  unfold partner
  split <;> omega

def mate (h : EvenRows P) (x : ↥P.cells) : ↥P.cells :=
  ⟨(x.val.1,partner x.val.2),by
    have hx : x.val.2 < P.rowLen x.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp x.prop
    have := h x.val.1
    rw [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_rowLen]
    unfold partner
    split <;> omega⟩

theorem mate_twice (h : EvenRows P) (x) : mate h (mate h x) = x :=
  Subtype.ext (Prod.ext rfl (partner_partner _))

def rowPairing (s : Tableau n P) (h : EvenRows P) : Pairing n := by
  let f := fun i ↦ s.symm (mate h (s i))
  have hf : Function.Involutive f := by
    intro i
    simp [f,mate_twice]
  refine ⟨⟨f,f,hf,hf⟩,Equiv.ext hf,?_⟩
  intro k hk
  change s.symm (mate h (s k)) = k at hk
  have e : partner (s k).val.2 = (s k).val.2 :=
    congrArg (fun x : ↥P.cells ↦ x.val.2) (s.symm_apply_eq.mp hk)
  unfold partner at e
  split at e <;> omega

theorem cell_mate (s : Tableau n P) (h : EvenRows P) (k) :
    (s ((rowPairing s h).val k)).val = ((s k).val.1,partner (s k).val.2) :=
  congrArg Subtype.val (s.apply_symm_apply _)

theorem row_constant (s : Tableau n P) (h : EvenRows P) :
    Constant (rowPairing s h) (rowWord s) :=
  fun k ↦ Fin.ext (by simpa only [rowWord] using congrArg Prod.fst (cell_mate s h k))

/-- The restriction to one color of a permutation preserving both colors. -/
def halfPerm (b : Fin n → Prop) [DecidablePred b] (g : Perm (Fin n))
    (h : ∀ x, b (g x) ↔ b x) : Perm (Fin n) where
  toFun x := if b x then g x else x
  invFun x := if b x then g⁻¹ x else x
  left_inv x := by by_cases hx : b x <;> simp [hx,h]
  right_inv x := by
    have hi : b (g.symm x) ↔ b x := by simpa using (h (g⁻¹ x)).symm
    by_cases hx : b x <;> simp [hx,hi]

theorem even_sign (m : Pairing n) (b : Fin n → Prop) [DecidablePred b]
    (hb : ∀ x, b (m.val x) ↔ ¬ b x)
    (g : Perm (Fin n)) (hg : ∀ x, b (g x) ↔ b x)
    (hc : ∀ x, g (m.val x) = m.val (g x)) : signC g = 1 := by
  let r := halfPerm b g hg
  have hr (x) : r x = if b x then g x else x := rfl
  have he : g = m.val * r * (m.val * r) := by
    apply Equiv.ext
    intro x
    by_cases hx : b x <;> simp only [Perm.mul_apply,hr,hb,hg,hx,ite_true,ite_false,
      not_false_eq_true,not_true_eq_false,hc,twice]
  rw [he,map_mul,signC_mul_self]

/-- A surviving column permutation moves both columns of every pair
by the same permutation. Its sign is positive. -/
theorem surviving_sign (s : Tableau n P) (h : EvenRows P) (g : columnGroup s)
    (hc : Constant (rowPairing s h) (rowWord s ∘ (g.val⁻¹ : Perm (Fin n)))) :
    signC g.val = 1 := by
  let m := rowPairing s h
  have hg (x) : (s (g.val⁻¹ x)).val.2 = (s x).val.2 := (columnGroup s).inv_mem g.prop x
  rw [← signC_inv]
  apply even_sign m (fun x ↦ (s x).val.2 % 2 = 0)
  · intro x
    rw [cell_mate,partner_color]
  · intro x; rw [hg]
  · intro x
    apply s.injective
    apply Subtype.ext
    rw [cell_mate]
    refine Prod.ext (congrArg Fin.val (hc x)) ?_
    rw [hg,cell_mate,hg]

end BMSZ.Counting.Matching
