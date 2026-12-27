import CombUnipotent.Cartans.RealParameterSpCover

/-! # Lifted split signs and complex exponential rays on the twofold cover -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

def signsUp (t k : ℕ) : Cover.group A →* Torus t k A where
  toFun x := ⟨(signs t k 0 (Cover.project A x),Cover.phase A x),
    (Cover.phase_sq x).trans (factor_signs (Cover.project A x)).symm⟩
  map_one' := by apply Subtype.ext; apply Prod.ext <;> simp
  map_mul' x y := by apply Subtype.ext; apply Prod.ext <;> simp

theorem signsUp_deck : signsUp t k (Cover.deck A) = deck t k A := by
  apply Subtype.ext
  apply Prod.ext
  · exact map_one (signs t k 0 (A := A))
  · rfl

def up (v : Lie t k A) : Torus t k A :=
  ⟨(exponential v, Complex.exp ((∑ j, v.val (compactAxis j))/2)),by
    let s := ∑ j, v.val (compactAxis j)
    change Complex.exp (s/2) * Complex.exp (s/2) = factor t k A (exponential v)
    rw [← Complex.exp_add,add_halves,factor_exp]⟩

theorem up_zero : up (0 : Lie t k A) = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · exact RealTorus.exp_zero
  · change Complex.exp ((∑ _ : Fin k, (0:ℂ))/2) = 1
    simp

theorem up_add (v w : Lie t k A) : up (v+w) = up v * up w := by
  apply Subtype.ext
  apply Prod.ext
  · exact RealTorus.exp_add _ _
  · change Complex.exp ((∑ j, (v.val (compactAxis j)+w.val (compactAxis j)))/2) =
      Complex.exp ((∑ j, v.val (compactAxis j))/2) *
      Complex.exp ((∑ j, w.val (compactAxis j))/2)
    rw [sum_add_distrib,add_div,Complex.exp_add]

theorem decomposition (z : Torus t k A) :
    ∃ x : Cover.group A, ∃ v : Lie t k A, z = signsUp t k x * up v := by
  let y := project t k A z
  let x := Cover.lift (component y)
  let v := RealTorus.lift y
  have h : project t k A z = project t k A (signsUp t k x * up v) :=
    (RealTorus.decomposition y).symm
  rcases fiber h with h|h
  · exact ⟨x,v,h⟩
  · exact ⟨Cover.deck A * x,v,by rw [map_mul,signsUp_deck,mul_assoc,h]⟩

theorem unit (z : Torus t k A) : IsUnit z := by
  obtain ⟨x,v,rfl⟩ := decomposition z
  refine IsUnit.mul (Group.isUnit x |>.map (signsUp t k)) ?_
  exact ⟨Units.mkOfMulEqOne (up v) (up (-v)) (by rw [← up_add,add_neg_cancel,up_zero]),rfl⟩

end BMSZ.Counting.CartanSp.Meta
