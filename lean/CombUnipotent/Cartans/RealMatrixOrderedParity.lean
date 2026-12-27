import CombUnipotent.Cartans.RealMatrixOrderedVolume

/-! # Signed permutations and the actual wedge in Counting (6.7) -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines
open CartanB.Langlands (Axis N)
open CartanD.Langlands
variable {t s r n : ℕ} {A B G : Type}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {H K : Subgroup (V ≃ₗ[ℂ] V)} [DecidableEq A] [Fintype A]

variable (a : Place C H t s r A) (o : Axis t s r A ≃ Fin n)
  (q w : SignedPerm (Merged t s r A))

def slotPerm := (slots o).permCongr (onLines (Merge t s r A w))

theorem slot_parity : ((Perm.sign (slotPerm o w)).val : ℂ) = parity w := by
  rw [slotPerm,Perm.sign_permCongr,sign_onLines,Merge,parity_rename]

theorem flag_product : flag a o (q*w) = flag a o q ∘ slotPerm o w := by
  funext i
  simp [flag,lines,slotPerm,map_mul]

theorem flag_sign (F : V [⋀^Fin (2*n)]→ₗ[ℂ] ℂ) :
    F (flag a o (q*w)) = parity w * F (flag a o q) := by
  rw [flag_product,F.map_perm,← slot_parity o w]
  change (Perm.sign (slotPerm o w)).val • F (flag a o q) = _
  rw [zsmul_eq_mul]

theorem flag_cross {e : B ⊕ G ≃ Merged t s r A} (x : Parameter e o)
    [Fintype B] [Fintype G] (u : Wreath.joint B G)
    (b : Basis (Fin (2*n)) ℂ V) (hc : compatible a o x.chart b) :
    compatible a o (u.val • x).chart b := by
  intro F
  have he : parity (block e u.val) = 1 :=
    (parity_rename e (Roots.blocks u.val)).trans u.property
  rw [cross_chart,flag_sign,Wreath.parity_inv,he,one_mul,hc F]

end BMSZ.Counting.RealMatrix.TypeDModel
