import CombUnipotent.Cartans.RealParameterSpActual

/-! # Normalizers act by compact representatives on the actual covering Cartans -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

open RealMatrix Regular Standard FormData Lines Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)}
  (p : Standard.Position C H (Chart.realSympl t k A))
local notation "B" => Chart.realSympl t k A

variable {H' : Subgroup (V ≃ₗ[ℂ] V)} (q : Standard.Position C H' (Chart.realSympl t k A))
  (w : Normal (Fin t) A k)

def pullAbove : above q →* above p :=
  (aboveEquiv p).symm.toMonoidHom.comp ((pullUp w).comp (aboveEquiv q).toMonoidHom)

theorem transport {f : V ≃ₗ[ℂ] V}
    (hc : Carries (p.through q f) (onLines (includeNormal w))) (a : above p) (b : above q) :
    ((∀ x, f (a.val.1.val x) = b.val.1.val (f x)) ∧ a.val.2 = b.val.2) ↔
      a = pullAbove p q w b := by
  rw [p.transport_iff q hc]
  change _ ↔ a = (aboveEquiv p).symm (pullUp w (aboveEquiv q b))
  rw [← (aboveEquiv p).injective.eq_iff, MulEquiv.apply_symm_apply]
  constructor
  · rintro ⟨h,k⟩
    exact Subtype.ext (Prod.ext (Subtype.ext h) (congrArg Units.val k))
  · intro h
    have he := congrArg Subtype.val h
    exact ⟨congrArg (fun z ↦ z.1.val) he, Units.ext (congrArg Prod.snd he)⟩

include p q in
theorem compact_rep :
    ∃ f, Sends C f H H' ∧ f ∈ C.compactGroup ∧
      Carries (p.through q f) (onLines (includeNormal w)) := by
  let l := (B).lift _ ((FiniteWeyl.sp t k A).allowed w)
  have hm : Carries (p.through q (p.move q l.iso).map) (onLines (includeNormal w)) := by
    rw [p.through_move]
    exact ⟨_,l.lines⟩
  exact ⟨_, p.carries_sends q (p.move_real q _) hm,
    C.mem_compactGroup.mpr ⟨p.move_real q _,(p.move q l.iso).h⟩, hm⟩

end BMSZ.Counting.CartanSp.Meta
