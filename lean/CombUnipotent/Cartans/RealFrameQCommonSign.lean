import CombUnipotent.Cartans.RealFrameQCommonD

/-! # The matrix test for the two signs on the common source -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module RealMatrix Regular Standard
open Cartans Diagonal
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p q n t s r u : ℕ}
  {U U' : Subgroup (V ≃ₗ[ℂ] V)} {G : Type} [Fintype G]

open Langlands

local instance : DecidableEq (Fin 0) := fun _ _ ↦ Classical.propDecidable _

/-- The permutation of lines induced by the actual returning isometry. -/
def Langlands.Marked.Seen {T K L B : Type} [Group L] {M : Model T K L t s r}
    {e : B ⊕ G ≃ Axis T K} {o : I t s r ≃ Fin n} (y : Marked C M e o)
    (f : V ≃ₗ[ℂ] V) (g : H (Fin t) × L) : Prop :=
  Carries (y.place.through y.place f) (M.W.lines g)

namespace CShape
variable (x : CShape u G p q) (d : InC C p q)
  (w : (actual d x).stab) {f : V ≃ₗ[ℂ] V}

theorem compact_return :
    ∃ f, (x.point d).Via (x.point d) w.val f ∧ f ∈ C.compactGroup := by
  obtain ⟨f,hf,hk⟩ :=
    (x.origin d).matrix (x.start d) _ _ signC_sq w
  exact ⟨f,(x.via d w.val f).mpr hf,hk⟩

theorem return_sign (hf : (x.point d).Via (x.point d) w.val f)
    {g : Q.QC x.pairs x.s x.r}
    (hg : (x.point d).Seen f g) :
    (actual d x).sign w = imaginary _ (signC x.s x.r) g :=
  (x.origin d).value (x.start d) _ _ signC_sq w ((x.via d w.val f).mp hf) hg

end CShape

namespace DShape
variable (x : DShape u G) (d : InD C (2*u+Fintype.card G))
  (w : (actual d x).stab) {f : V ≃ₗ[ℂ] V}

theorem compact_return :
    ∃ f, (x.point d).Via (x.point d) w.val.val f ∧ f ∈ C.compactGroup := by
  obtain ⟨f,hf,hk⟩ :=
    (x.origin d).matrix (x.start d) _ _ (ordinary_sq true) w
  exact ⟨f,(x.via d w.val f).mpr hf,hk⟩

theorem return_sign (hf : (x.point d).Via (x.point d) w.val.val f)
    {g : Q.QD x.pairs x.k}
    (hg : (x.point d).Seen f g) :
    (actual d x).sign w = imaginary _ (ordinary true) g :=
  (x.origin d).value (x.start d) _ _ (ordinary_sq true) w ((x.via d w.val f).mp hf) hg

end DShape

end BMSZ.Counting.CartanQ
