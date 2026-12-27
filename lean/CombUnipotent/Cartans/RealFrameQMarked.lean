import CombUnipotent.Cartans.RealFrameQLayout

/-! # All the character families on an actual quaternionic subgroup -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealMatrix Standard Regular
open CartanB.Langlands.Chamber (Plane)
variable {t s r n : ℕ} {T K L B G : Type} [Group L]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {M : Model T K L t s r} {e : B ⊕ G ≃ Axis T K} {o : I t s r ≃ Fin n}

structure Marked (C : ClassicalSpace V) (M : Model T K L t s r)
    (e : B ⊕ G ≃ Axis T K) (o : I t s r ≃ Fin n) where
  group : Subgroup (V ≃ₗ[ℂ] V)
  place : Standard.Position C group M.base
  param : M.family e o

namespace Marked
variable (x : Marked C M e o)

def read := (chart M.a M.b).symm x.param.chart

theorem chart_read : chart M.a M.b x.read = x.param.chart :=
  (chart _ _).apply_symm_apply _

theorem good : Good (colors e x.read) := by
  rw [← admissible_iff M.a M.b e x.read M.axial (M.roots o),chart_read]
  exact x.param.family.admissible

def character (ν : B ⊕ G → ℤ) : x.group →* ℂ :=
  (x.param.family.atWeight ν).comp x.place.torus.toMonoidHom

variable {U : Subgroup (V ≃ₗ[ℂ] V)}

def make (p : Standard.Position C U M.base) (o : I t s r ≃ Fin n)
    (v : SignedPerm (Axis T K)) (h : Good (colors e v)) : Marked C M e o where
  group := U
  place := p
  param := realize _ _ _ ⟨chart M.a M.b v,(admissible _ _ _ _).mp
    ((admissible_iff M.a M.b e v M.axial (M.roots o)).mpr h)⟩

theorem read_make (p : Standard.Position C U M.base) (o : I t s r ≃ Fin n)
    (v : SignedPerm (Axis T K)) (h : Good (colors e v)) : (make (M := M) p o v h).read = v :=
  (chart _ _).symm_apply_apply _

theorem full : make (M := M) x.place o x.read x.good = x := by
  obtain ⟨U,p,y⟩ := x
  exact congrArg (Marked.mk U p) (Param.ext (chart_read _))

end Marked

end BMSZ.Counting.CartanQ.Langlands
