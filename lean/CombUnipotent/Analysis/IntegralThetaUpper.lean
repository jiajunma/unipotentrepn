import CombUnipotent.Analysis.IntegralThetaFiltration
import CombUnipotent.Analysis.IntegralThetaBound

/-! # Proposition 8.16, including arbitrary equivariant quotients -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module TensorProduct
open scoped Classical TensorProduct

universe u
variable {R S : Type*} [CommRing R] [CommRing S] {G H : Type*}
  {A M N : Type u} [AddCommGroup A] [Module R A] [Module S A] [SMulCommClass R S A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {B C : Type*} [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B]
  [AddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C]
  {a : G → A → A} {u : G → M →+ M} {t : H → N →+ N}
  {p : A ⊗[R] M →ₗ[S] N}
  {b : TargetMove R S H a} {I : Ideal R} {J : Ideal S} {l m : ℕ}
  {D : Associated.{u} R G B} {E : Associated.{u} S H C}
  {θ : B →+ C}

/-- The geometric calculation of Proposition 8.12 is needed only for
modules already killed by the first power of the ideal. -/
def Reduced (D : Associated.{u} R G B) (E : Associated.{u} S H C)
    (θ : B →+ C) (b : TargetMove R S H a) (I : Ideal R) : Prop :=
  ∀ {F : Type u} [AddCommGroup F] [Module R F] (v : G → F →+ F),
    D.valid v → I ≤ Module.annihilator R F →
    E.valid (b.action v) ∧ E.value (b.action v) = θ (D.value v)

theorem Associated.valid_layer (hu : D.valid u) (hs : Preserves u I) (n : ℕ) :
    D.valid (hs.action n) :=
  (Associated.of_surjection (Associated.of_inclusion hu (hs.powers n))
    (t := hs.action n) (multiple _ I).mkQ (multiple _ I).mkQ_surjective
    (fun _ _ ↦ rfl)).1

theorem ThetaQuotient.upper (w : ThetaQuotient a u p) (e : b.Pairs p t)
    (hs : Preserves u I) (hu : D.valid u) (ht : E.valid t)
    (hm : power M I m = ⊥) (hr : Reduced D E θ b I) :
    E.value t ≤ θ (D.value u) := by
  rw [Associated.filtration ht (Image.part p I) (e.stable I)
    (Image.step p I) (Image.start p I w.onto) m (Image.finish p I m hm),
    Associated.powers hu hs m hm,map_sum]
  apply Finset.sum_le_sum
  intro n _
  obtain ⟨hv,hv'⟩ := hr (hs.action n) (Associated.valid_layer hu hs n) (layer_killed M I n)
  rw [← hv']
  exact (Associated.of_surjection hv (w.project hs n) (w.project_onto hs n)
    (TargetMove.project_equivariant e w hs n)).2

theorem ThetaQuotient.bounded_upper (w : ThetaQuotient a u p) (e : b.Pairs p t)
    (hs : Preserves u I) (hu : D.valid u) (hm : power M I m = ⊥)
    (hJ : Transport A I J l) (ht : (∃ n, power N J n = ⊥) → E.valid t)
    (hr : Reduced D E θ b I) :
    power N J (l*m) = ⊥ ∧ E.value t ≤ θ (D.value u) := by
  have hn := Image.bounded p hJ w.onto hm
  exact ⟨hn,w.upper e hs hu (ht ⟨_,hn⟩) hm hr⟩

theorem proposition_8_16 (hs : Preserves u I) (hu : D.valid u)
    (hm : power M I m = ⊥) (hJ : Transport A I J l)
    (ht : (∃ n, power (Theta R S a u) J n = ⊥) → E.valid (b.action u))
    (hr : Reduced D E θ b I) :
    power (Theta R S a u) J (l*m) = ⊥ ∧ E.value (b.action u) ≤ θ (D.value u) :=
  ThetaQuotient.identity.bounded_upper (b := b) (b.action_tmul u) hs hu hm hJ ht hr

end BMSZ.Analysis.SectionTen.Moment
