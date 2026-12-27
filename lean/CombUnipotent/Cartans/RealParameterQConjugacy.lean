import CombUnipotent.Cartans.RealParameterQCross

/-! # Real conjugation on all the characters, including the compact shifts -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB RealTorus Sum
variable {t s r : ℕ} {B G : Type}
variable {axial : Bool} {e : B ⊕ G ≃ I t s r} {d : Roots t s r}

open CartanB.Langlands (product_sign lattice_apply lattice_product)

def Covariant (axial : Bool) (d : Roots t s r) (g : SignedPerm (I t s r)) : Prop :=
  ∀ q, delta axial (d (g * q)) = lattice (Equiv.refl _) g (delta axial (d q))

variable (g q : SignedPerm (I t s r))

theorem residue_left (i : I t s r) :
    residue e (g * q) (g.π i) = residue e q i := by
  change (e.symm (q.π.symm (g.π.symm (g.π i)))).isRight = _
  rw [symm_apply_apply]
  rfl

theorem base_left (h : Covariant axial d g) :
    baseWeight axial e d (g * q) =
      lattice (Equiv.refl _) g (baseWeight axial e d q) := by
  funext x
  obtain ⟨i,rfl⟩ := g.π.surjective x
  rw [baseWeight,h q,Pi.add_apply,lattice_apply,lattice_apply]
  simp only [baseWeight,Directions.twiceWeight,residue_left,product_sign,Units.val_mul,
    refl_symm,refl_apply,Pi.zero_apply,mul_zero,add_zero,Pi.add_apply,mul_add]
  rcases Bool.eq_false_or_eq_true (residue e q i) with h'|h' <;> simp [h']

variable (hg : Lines.RealLines (Lines.onLines g)) (x y : Param axial e d)

theorem conjugate_zero (h : Covariant axial d g) (he : y.chart = g * x.chart) :
    y.family.atWeight 0 = (x.family.atWeight 0).comp (pull g hg) := by
  refine y.family.base_diff.unique ?_ (sign_unique _ _)
  rw [he,base_left g x.chart h]
  exact pull_differential g hg x.family.base_diff

theorem conjugate (h : Covariant axial d g) (he : y.chart = g * x.chart) (ν : B ⊕ G → ℤ) :
    y.family.atWeight ν = (x.family.atWeight ν).comp (pull g hg) := by
  rw [Gamma.translate_base _ ν,Gamma.translate_base x.family ν,
    conjugate_zero g hg x y h he]
  conv_lhs => arg 2; arg 1; rw [he,lattice_product]
  rw [← pull_algebraic hg]
  rfl

end BMSZ.Counting.CartanQ.Langlands
