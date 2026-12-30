import CombUnipotent.AC.ThetaExact

/-! # Three maps on powers and the prescribed image quotient -/

noncomputable section

namespace BMSZ.AC.Commutative
open Module Analysis.SectionTen.Moment
open scoped Classical TensorProduct

variable {R S G A M : Type} [CommRing R] [CommRing S]
  [AddCommGroup A] [Module R A] [Module S A] [SMulCommClass R S A]
  [AddCommGroup M] [Module R M]
  {a : G → A → A} {u : G → M →+ M} {I : Ideal R}
  (h : Preserves u I) (i : ℕ)

variable (S a)

/-- The map to the total lift is computed before forming its image. -/
def fromPower :
    Theta R S a (h.powers i).restrict →ₗ[S] Theta R S a u :=
  transfer S a (f := (power M I i).subtype) (fun _ _ ↦ rfl)

/-- Inclusion into the preceding power. -/
def nextPower :
    Theta R S a (h.powers (i+1)).restrict →ₗ[S] Theta R S a (h.powers i).restrict :=
  transfer S a (f := Submodule.inclusion (power_le M I i)) (fun _ _ ↦ rfl)

/-- Reduction in the source before lifting. -/
def toLayer :
    Theta R S a (h.powers i).restrict →ₗ[S] Theta R S a (h.action i) :=
  transfer S a (f := (multiple (power M I i) I).mkQ) (fun _ _ ↦ rfl)

theorem toLayer_onto : Function.Surjective (toLayer S a h i) :=
  transfer_onto _ (Submodule.mkQ_surjective _)

theorem fromPower_mk (z : A ⊗[R] power M I i) :
    fromPower S a h i ((diagonal R S a (h.powers i).restrict).mkQ z) =
      Image.restrict (diagonal R S a u).mkQ I i z := rfl

theorem fromPower_next (z : Theta R S a (h.powers (i+1)).restrict) :
    fromPower S a h i (nextPower S a h i z) = fromPower S a h (i+1) z := by
  obtain ⟨z,rfl⟩ := (diagonal R S a (h.powers (i+1)).restrict).mkQ_surjective z
  induction z using TensorProduct.inductionOn with
  | tmul => rfl
  | add _ _ hx hy => simp only [map_add,hx,hy]

theorem toLayer_exact : Function.Exact (nextPower S a h i) (toLayer S a h i) := by
  refine transfer_exact _ _ ?_ (Submodule.mkQ_surjective _)
  intro x
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,multiple_mem]
  exact ⟨fun hx ↦ ⟨⟨x.val,hx⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.prop⟩

end BMSZ.AC.Commutative
