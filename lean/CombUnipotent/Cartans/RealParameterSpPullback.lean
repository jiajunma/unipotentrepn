import CombUnipotent.Cartans.RealParameterSpDeterminant
import CombUnipotent.Cartans.RealParameterBAction

/-! # Conjugation in the determinant square-root model of the full Cartan -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

open CartanB.Langlands
variable (g : Normal (Fin t) A k)

abbrev onBase (g : Normal (Fin t) A k) := onTorus (expand g)

def onLie (g : Normal (Fin t) A k) :=
  tangentPull (includeNormal g) (real_lines (expand g))

omit [Fintype A] in
section
theorem onBase_exp (v : Lie t k A) :
    onBase g (exponential v) = exponential (onLie g v) :=
  pull_exp _ _ _

theorem onBase_sign (a : A → ℤˣ) :
    onBase g (signs t k 0 a) = signs t k 0 (fun i ↦ a (g.1.2.π i)) :=
  onTorus_signs _ _

theorem compact_sum (v : Lie t k A) :
    (∑ j, (onLie g v).val (compactAxis j)) =
      (∑ j, v.val (compactAxis j)) := by
  rw [← Equiv.sum_comp g.2 (fun j ↦ v.val (compactAxis j))]
  apply sum_congr rfl
  intro i _
  change 1 * v.val (compactAxis (g.2 i)) = _
  rw [one_mul]

end

theorem factor_pull (z : Base t k A) : factor t k A (onBase g z) = factor t k A z := by
  rw [← RealTorus.decomposition z,map_mul,map_mul,map_mul,onBase_sign,onBase_exp,
    factor_signs,factor_exp,factor_signs,factor_exp,compact_sum]
  congr 1
  exact congrArg (fun u : ℤˣ ↦ (u.val : ℂ)) (Equiv.prod_comp g.1.2.π (component z))

def pullUp (g : Normal (Fin t) A k) : Torus t k A →* Torus t k A where
  toFun x := ⟨(onBase g (project t k A x),phase t k A x),
    (phase_sq x).trans (factor_pull g _).symm⟩
  map_one' := by apply Subtype.ext; apply Prod.ext <;> simp
  map_mul' x y := by apply Subtype.ext; apply Prod.ext <;> simp

theorem pullUp_exp (v : Lie t k A) : pullUp g (up v) = up (onLie g v) := by
  apply Subtype.ext
  apply Prod.ext
  · exact onBase_exp g v
  · change Complex.exp _ = Complex.exp ((∑ j, (onLie g v).val (compactAxis j))/2)
    rw [compact_sum]

theorem pullUp_sign (a : Cover.group A) :
    pullUp g (signsUp t k a) = signsUp t k (Cover.relabel g.1.2 a) :=
  Subtype.ext (Prod.ext (onBase_sign g (Cover.project _ a)) rfl)

theorem extend_pull (m : Bool) (χ : Base t k A →* ℂ) :
    extend m (χ.comp (onBase g)) = (extend m χ).comp (pullUp g) := rfl

end BMSZ.Counting.CartanSp.Meta
