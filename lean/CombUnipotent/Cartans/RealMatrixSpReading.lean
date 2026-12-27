import CombUnipotent.Cartans.RealMatrixSpLabels

/-! # Reading a labelled transporter from the finite Weyl permutation -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Lines Regular
variable {t s r : ℕ} {A : Type} [Fintype A] {B : Chart t s r A}
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H H' : Subgroup (V ≃ₗ[ℂ] V)} (p : Standard.Position C H B) (q : Standard.Position C H' B)
  {f : V ≃ₗ[ℂ] V} (x y : SignedPerm (Axes t s r A))

namespace FiniteWeyl
variable {W : Type} [Group W] (F : FiniteWeyl B W)

include p q in
theorem read (h : Sends C f H H') : ∃! w : W, Carries (p.through q f) (F.lines w) := by
  obtain ⟨e,hc,_⟩ := p.orbit q h
  obtain ⟨w,rfl,_⟩ := (F.image e).mp (p.allowed q h.real hc)
  exact ⟨w,hc,fun _ hz ↦ F.faithful (hz.unique hc)⟩

theorem labelled {w : W} (h : Carries (p.through q f) (F.lines w)) :
    sameLines p q x y f ↔ y = F.incl w * x := by
  rw [lines_iff p q x y h,← onLines_injective.eq_iff (a := y),map_mul]
  rfl

include p q in
theorem compact (w : W) :
    ∃ f, Sends C f H H' ∧ f ∈ C.compactGroup ∧ Carries (p.through q f) (F.lines w) := by
  let l := B.lift _ (F.allowed w)
  have hm : Carries (p.through q (p.move q l.iso).map) (F.lines w) := by
    rw [p.through_move]
    exact ⟨_,l.lines⟩
  exact ⟨_, p.carries_sends q (p.move_real q _) hm,
    C.mem_compactGroup.mpr ⟨p.move_real q _,(p.move q l.iso).h⟩, hm⟩
end FiniteWeyl

end BMSZ.Counting.RealMatrix.Standard
