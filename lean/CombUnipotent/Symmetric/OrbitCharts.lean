import CombUnipotent.Symmetric.CartanModules

/-! # Transport the stabilizer characters of Theorem 4.5 to the type A block subgroups -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {a b n m z : ℕ} {P Q R : YoungDiagram}

open BMSZ.Counting.Cartans

/-- Coordinates supplied by classification of the real Cartans.
The diagram records the stabilizer embedding up to conjugation. -/
structure Charts (Y : OrbitTable (Perm (Fin n))) (T : Cartans n) where
  full : Function.Surjective Y.incl
  indices : T.I ≃ Y.C
  stab (i : T.I) : (T.term i).K ≃ Y.stab (indices i)
  shift (i : T.I) : Y.ambient
  square (i : T.I) (g : (T.term i).K) :
    (stab i g).val * shift i = shift i * Y.incl ((T.term i).incl g)
  sign (i : T.I) (g : (T.term i).K) : Y.sign (indices i) (stab i g) = (T.term i).χ g

namespace Charts
variable {T : Cartans n} {Y : OrbitTable (Perm (Fin n))} (D : Charts Y T)
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Perm (Fin n)) V}

theorem entry (i : T.I) (w : Perm (Fin n)) :
    (T.term i).rep.character w = Y.term (D.indices i) w := by
  let e := MulEquiv.ofBijective Y.incl ⟨Y.inj,D.full⟩
  let S := T.term i
  let A := characterLine S.χ
  let B := characterLine (Y.sign (D.indices i))
  let ψ := (Y.stab (D.indices i)).subtype
  have he : (ind Y.incl S.rep).character = (ind ψ B).character := by
    rw [Inducer.rep,CrossAction.trans]
    refine CrossAction.transport _ _ _ _ (D.stab i) (D.shift i) (D.square i) ?_
    intro g
    rw [line_char,line_char]
    exact D.sign i g
  change (ind e.toMonoidHom S.rep).character = _ at he
  rw [CrossAction.along_iso] at he
  change S.rep.character w = (ind ψ B).character (e w)
  rw [← he]
  change S.rep.character w = S.rep.character (e.symm (e w))
  rw [e.symm_apply_apply]

include D in
theorem iso (h : Y.Standard ρ) : Nonempty (ρ.Equiv T.rep) := by
  apply CrossAction.char_iff.mp
  funext g
  rw [h,← Equiv.sum_comp D.indices]
  exact (sum_congr rfl fun i _ ↦ (D.entry i g).symm).trans
    (char_sum (fun i : T.I ↦ (T.term i).rep) g).symm

end Charts

end BMSZ.Counting.Symmetric
