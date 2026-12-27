import CombUnipotent.Cartans.RealFrameQMarked

/-! # A marked transporter carries every original subgroup character -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealMatrix Standard Regular
open CartanB.Langlands.Chamber (Plane)
variable {t s r n : ℕ} {T K L B G : Type} [Group L]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {M : Model T K L t s r} {e : B ⊕ G ≃ Axis T K} {o : I t s r ≃ Fin n}

local instance : DecidableEq (Fin 0) := fun _ _ ↦ Classical.propDecidable _

namespace Marked
variable (x y : Marked C M e o) (u : CartanSp.Cross B G)
  {f : V ≃ₗ[ℂ] V} {g : H T × L}

/-- A real transporter of the two marked families after applying (4.5). -/
def Via (f : V ≃ₗ[ℂ] V) : Prop :=
  Sends C f x.group y.group ∧ ∃ z : M.family e o, Cross u x.param z ∧
    sameLines x.place y.place z.chart y.param.chart f ∧
    ∀ ν (a : x.group) (b : y.group), (∀ v, f (a.val v) = b.val (f v)) →
      y.character ν b = z.family.atWeight ν (x.place.torus a)

theorem via_iff
    (hf : Sends C f x.group y.group)
    (hc : Carries (x.place.through y.place f) (M.W.lines (move M.a g))) :
    x.Via y u f ↔ y.read * block e u = realMap _ M.φ g * x.read := by
  rw [← M.transport,chart_read,chart_read]
  constructor
  · rintro ⟨_,z,hz,hl,_⟩
    rw [(M.W.labelled _ _ _ _ hc).mp hl,hz.1,mul_assoc _ _ (block _ u),
      inv_mul_cancel_right]
  · intro he
    obtain ⟨z,hz,_⟩ := cross_unique u x.param
    have hh : y.param.chart = M.W.incl (move M.a g) * z.chart := by
      rw [hz.1,← mul_assoc,← he,mul_inv_cancel_right]
    refine ⟨hf,z,hz,(M.W.labelled _ _ _ _ hc).mpr hh,?_⟩
    intro ν a b hab
    have ha : x.place.torus a =
        RealTorus.pull (M.W.incl (move M.a g)) (M.lines _) (y.place.torus b) :=
      Subtype.ext ((x.place.transport_iff y.place hc a b).mp hab)
    change y.param.family.atWeight ν (y.place.torus b) = _
    rw [ha,conjugate _ (M.lines _) z y.param (M.covariant o _) hh]
    rfl

end Marked

end BMSZ.Counting.CartanQ.Langlands
