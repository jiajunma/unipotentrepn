import CombUnipotent.Cartans.RealParameterDCross
import CombUnipotent.Cartans.RealParameterBAction

/-! # Real conjugation on the complete type D parameter families -/

noncomputable section

namespace BMSZ.Counting.CartanD.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
open CartanB.Langlands (Axis N)
open CartanB (unitSign Directions lattice Split Frame)
variable {t s r n : ℕ} {A B G : Type}
  {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}

open CartanB (realIncl residue)
open CartanB.Langlands (residue_left product_sign lattice_apply lattice_product onTorus
  onTorus_signs real_lines)

theorem base_left (e : B ⊕ G ≃ Merged t s r A) (o : Axis t s r A ≃ Fin n)
    (g : N t s r A) (q : SignedPerm (Merged t s r A)) :
    base e o (incl g * q) = lattice (Equiv.refl _) (realIncl g) (base e o q) := by
  funext x
  obtain ⟨i,rfl⟩ := (realIncl g).π.surjective x
  rw [base,map_mul,merge_incl,delta_left,Pi.add_apply,lattice_apply,lattice_apply]
  simp only [base,Directions.twiceWeight,half_eq,map_mul,merge_incl,residue_left,product_sign,
    Units.val_mul,refl_symm,refl_apply,Pi.zero_apply,mul_zero,add_zero,Pi.add_apply,mul_add]
  cases residue (order e) (Merge t s r A q) i <;> simp

variable [Fintype A]

/-- Real conjugacy on the fixed Cartan. Each character is pulled back
through the actual action on the real torus. -/
def Conjugate (g : N t s r A) (x y : Parameter e o) : Prop :=
  y.chart = incl g * x.chart ∧
    ∀ ν, y.family.atWeight ν = (x.family.atWeight ν).comp (onTorus g)

theorem Conjugate.unique {g : N t s r A} {x y z : Parameter e o}
    (hy : Conjugate g x y) (hz : Conjugate g x z) : y = z := by
  apply (identify e o).injective
  refine CartanSp.Parameter.ext (hy.1.trans hz.1.symm) ?_
  change y.family.split = z.family.split
  rw [Gamma.split,Gamma.split,hy.2 0,hz.2 0]

theorem conjugate_split (o : Axis t s r A ≃ Fin n) (g : N t s r A) (v : Packet s r e) :
    (realize e o (g • v)).family.split =
      (((realize e o v).family.atWeight 0).comp (onTorus g)).comp (signs t s r) := by
  apply MonoidHom.ext
  intro x
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,onTorus_signs]
  change _ = (realize e o v).family.split (fun a ↦ x (g.1.1.2.π a))
  rw [realize_split,realize_split,v.character_change]
  rfl

theorem conjugate_zero (o : Axis t s r A ≃ Fin n) (g : N t s r A) (v : Packet s r e) :
    (realize e o (g • v)).family.atWeight 0 =
      ((realize e o v).family.atWeight 0).comp (onTorus g) := by
  refine (realize e o (g • v)).family.base_diff.unique ?_ (conjugate_split o g v)
  change Differential _ (base e o (incl g * v.chart))
  rw [base_left e o g v.chart]
  exact pull_differential (realIncl g) (real_lines g) (realize e o v).family.base_diff

theorem conjugate_realize (o : Axis t s r A ≃ Fin n) (g : N t s r A) (v : Packet s r e) :
    Conjugate g (realize e o v) (realize e o (g • v)) := by
  refine ⟨rfl,fun ν ↦ ?_⟩
  rw [Gamma.translate_base _ ν,Gamma.translate_base (realize e o v).family ν,
    conjugate_zero o g v]
  change _ * algebraic (lattice (order e) (Merge t s r A (incl g * v.chart)) ν) = _
  rw [map_mul,merge_incl,lattice_product,← pull_algebraic (real_lines g)]
  rfl

end BMSZ.Counting.CartanD.Langlands
