import CombUnipotent.Specht.RestrictedTests
import CombUnipotent.Specht.SignedCount

/-! # Why the reverse ordering cannot contribute in type D -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open DualPart DualPart.Weyl Pieri Orbit
variable {xs : DualPart} {P Q : YoungDiagram}

theorem D_right_le (w : Ordinary .D P Q) : Q.colLen 0 ≤ P.colLen 0 := by
  have hd := w.rightOK.2.2.2 (by simp [DRCSymbol.allowed])
  have hc := w.rightOK.2.2.1 (by simp [DRCSymbol.allowed])
  have hr := w.rightOK.2.1 (by simp [DRCSymbol.allowed])
  have hs := w.rightOK.1 (by simp [DRCSymbol.allowed])
  have hq : Q = w.left.dot := hd.trans (hc.trans (hr.trans (hs.trans w.base.symm)))
  exact (congrArg (fun A : YoungDiagram ↦ A.colLen 0) hq).le.trans
    (((vertical_iff.mp w.left.addS 0).2.trans (vertical_iff.mp w.left.addR 0).2).trans
      ((w.left.addC 0).1.trans (w.left.addD 0).1))

abbrev Parameters (γ : RootType) := Sizes (columns γ) (rows γ)
abbrev datum (γ : RootType) := inducing (columns γ) (rows γ)

theorem D_reverse_zero (h : OrbitInput xs .D) (hn : xs ≠ []) (w : Selected xs .D)
    (k : Parameters .D) : (datum .D k).mult (R xs .D w.val) (L xs .D w.val) = 0 := by
  by_contra he
  let x : Indices (columns .D) (rows .D) (R xs .D w.val) (L xs .D w.val) :=
    ⟨k,⟨0,Nat.pos_of_ne_zero he⟩⟩
  exact (left_higher_D h hn w.val w.val).not_ge
    (D_right_le (ordinaryTables .D _ _ (termsEquiv _ _ _ _ x)))

theorem D_restrict_eq (h : OrbitInput xs .D) (w : Selected xs .D) (i : Branch)
    (k : Parameters .D) :
    (datum .D k).evenTest (L xs .D w.val) (R xs .D w.val) i =
      (datum .D k).mult (L xs .D w.val) (R xs .D w.val) := by
  rw [Source.even_test_eq]
  split
  · exact add_zero _
  · next hd =>
    have hn : xs ≠ [] := by
      intro hx
      have hc := lemma_8_4_D h w.prop
      rw [order_off_diag (p := shapes xs .D w.val) hd,
        ite_eq_left (by rw [hx]; decide)] at hc
      contradiction
    rw [D_reverse_zero h hn,add_zero]

abbrev EvenAt (γ : RootType) (P Q : YoungDiagram) (i : Branch) (z : Signs) :=
  {x : Σ k : Parameters γ, Fin ((datum γ k).evenTest P Q i) // classicalSign γ x.1 = z}

abbrev EvenD (xs : DualPart) (i : Branch) (z : Signs) :=
  Σ w : Selected xs .D, EvenAt .D (L xs .D w.val) (R xs .D w.val) i z

def evenDEquiv (h : OrbitInput xs .D) (i : Branch) (z : Signs) :
    EvenD xs i z ≃ SelectedTerms xs .D z :=
  Equiv.sigmaCongrRight fun w ↦
    (Equiv.sigmaCongrRight fun k ↦ finCongr (D_restrict_eq h w i k)).subtypeEquiv fun _ ↦ Iff.rfl

end BMSZ.Counting.Wreath
