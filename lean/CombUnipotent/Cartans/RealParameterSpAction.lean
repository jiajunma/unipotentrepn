import CombUnipotent.Cartans.RealParameterSpEquivariance

/-! # Conjugation by real Weyl representatives on complete families of characters -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB Sum RealTorus
variable {t k : ℕ} {A B G : Type}
variable [Fintype A] {m : Bool} {e : B ⊕ G ≃ Axis t k A} {d : Roots t k A}

open CartanB.Langlands (real_lines lattice_product)

def Conjugate (g : N t k A) (x y : Param m e d) : Prop :=
  y.chart = includeNormal g * x.chart ∧
    ∀ ν, y.family.atWeight ν = (x.family.atWeight ν).comp (Meta.pullUp g)

theorem Conjugate.unique {g : N t k A} {x y z : Param m e d}
    (hy : Conjugate g x y) (hz : Conjugate g x z) : y = z :=
  Param.ext (hy.1.trans hz.1.symm) ((hy.2 0).trans (hz.2 0).symm)

theorem conjugate_split (d : Roots t k A) (g : N t k A) (v : ParameterFrame m e) :
    (realize m e d (g • v)).family.ordinary.split =
      (((realize m e d v).family.ordinary.atWeight 0).comp (Meta.onBase g)).comp
        (signs t k 0) := by
  apply MonoidHom.ext
  intro x
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,Meta.onBase_sign]
  change _ = (realize m e d v).family.ordinary.split (fun a ↦ x (g.1.2.π a))
  rw [realize_split,realize_split,v.character_change]
  rfl

theorem conjugate_zero (h : Covariant d) (g : N t k A) (v : ParameterFrame m e) :
    (realize m e d (g • v)).family.ordinary.atWeight 0 =
      ((realize m e d v).family.ordinary.atWeight 0).comp (Meta.onBase g) := by
  refine (realize m e d (g • v)).family.ordinary.base_diff.unique ?_ (conjugate_split d g v)
  change Differential _ (baseWeight m e d (includeNormal g * v.chart) - Meta.correction m)
  rw [normalized_left m e g v.chart h]
  exact pull_differential (includeNormal g) (real_lines (expand g))
    (realize m e d v).family.ordinary.base_diff

theorem conjugate_realize (h : Covariant d) (g : N t k A) (v : ParameterFrame m e) :
    Conjugate g (realize m e d v) (realize m e d (g • v)) := by
  refine ⟨rfl,fun ν ↦ ?_⟩
  rw [Meta.Family.actual,Meta.Family.actual (realize m e d v).family,← Meta.extend_pull]
  apply congrArg (Meta.extend _)
  rw [Gamma.translate_base _ ν,Gamma.translate_base (realize m e d v).family.ordinary ν,
    conjugate_zero h g v]
  change _ * algebraic (lattice e (includeNormal g * v.chart) ν) = _
  rw [lattice_product]
  exact congrArg (fun χ ↦ ((realize m e d v).family.ordinary.atWeight 0).comp (Meta.onBase g) * χ)
    (pull_algebraic (real_lines (expand g)) (lattice e v.chart ν)).symm

end BMSZ.Counting.CartanSp.Langlands
