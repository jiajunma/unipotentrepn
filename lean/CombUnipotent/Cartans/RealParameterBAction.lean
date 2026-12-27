import CombUnipotent.Cartans.RealTorusLattice
import CombUnipotent.Cartans.RealParameterBCross

/-! # Conjugation by the real Weyl group on the complete odd orthogonal families -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t s r : ℕ} {A B G : Type} {e : B ⊕ G ≃ Axis t s r A}
  {d : ChoiceOfRoots t s r A}

theorem real_lines (g : N t s r A) : Lines.RealLines (Lines.onLines (realIncl g)) :=
  (Lines.realLines_iff _).mpr ⟨(g.1.1.1,((g.1.2,g.2),g.1.1.2)),rfl⟩

def onTorus (g : N t s r A) : Diagonal t s r A →* Diagonal t s r A :=
  pull (realIncl g) (real_lines g)

theorem onTorus_signs (g : N t s r A) (x : A → ℤˣ) :
    onTorus g (signs t s r x) = signs t s r (fun a ↦ x (g.1.1.2.π a)) := by
  apply diagonal_ext
  rintro (i|(k|a)) <;> rfl

variable [Fintype A]

/-- Real conjugacy on the fixed Cartan. Each character is pulled back
through the actual action on the real torus. -/
def Conjugate (g : N t s r A) (x y : Parameter e d) : Prop :=
  y.chart = realIncl g * x.chart ∧
    ∀ ν, y.family.atWeight ν = (x.family.atWeight ν).comp (onTorus g)

theorem Conjugate.unique {g : N t s r A} {x y z : Parameter e d}
    (hy : Conjugate g x y) (hz : Conjugate g x z) : y = z := by
  apply (identify e d).injective
  refine LocalParameter.ext (hy.1.trans hz.1.symm) ?_
  change y.family.split = z.family.split
  rw [Gamma.split,Gamma.split,hy.2 0,hz.2 0]

theorem conjugate_split (d : ChoiceOfRoots t s r A) (g : N t s r A) (v : Frame e) :
    (realize e d (g • v)).family.split =
      (((realize e d v).family.atWeight 0).comp (onTorus g)).comp (signs t s r) := by
  apply MonoidHom.ext
  intro x
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,onTorus_signs]
  change _ = (realize e d v).family.split (fun a ↦ x (g.1.1.2.π a))
  rw [realize_split,realize_split,v.character_change]
  rfl

theorem conjugate_zero (h : Covariant d) (g : N t s r A) (v : Frame e) :
    (realize e d (g • v)).family.atWeight 0 =
      ((realize e d v).family.atWeight 0).comp (onTorus g) := by
  refine (realize e d (g • v)).family.base_diff.unique ?_ (conjugate_split d g v)
  change Differential _ (baseWeight e d (realIncl g * v.chart))
  rw [base_left e g v.chart h]
  exact pull_differential (realIncl g) (real_lines g) (realize e d v).family.base_diff

theorem conjugate_realize (h : Covariant d) (g : N t s r A) (v : Frame e) :
    Conjugate g (realize e d v) (realize e d (g • v)) := by
  refine ⟨rfl,fun ν ↦ ?_⟩
  rw [Gamma.translate_base _ ν,Gamma.translate_base (realize e d v).family ν,
    conjugate_zero h g v]
  change _ * algebraic (lattice e (realIncl g * v.chart) ν) = _
  rw [lattice_product,← pull_algebraic (real_lines g)]
  rfl

end BMSZ.Counting.CartanB.Langlands
