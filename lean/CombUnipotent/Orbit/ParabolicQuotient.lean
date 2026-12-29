import CombUnipotent.Orbit.ParabolicExtendForm
import CombUnipotent.Orbit.ParabolicCycle

/-! # Orbit sets and the fixed fibre in Appendix A -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}


/-- Descend a possibly many-valued correspondence to orbit sets.
The graph specifies the resulting equivalence uniquely. -/
theorem quotient_of_relation {α β : Type*} (p : Setoid α) (q : Setoid β) (G : α → β → Prop)
    (ha : ∀ x, ∃ y, G x y) (hb : ∀ y, ∃ x, G x y)
    (hr : ∀ x y x' y', G x y → G x' y' → (p.r x x' ↔ q.r y y')) :
    ∃! e : Quotient p ≃ Quotient q, ∀ x y, G x y →
      e (Quotient.mk p x) = Quotient.mk q y := by
  choose f hf using ha
  have hd (x x') : p.r x x' ↔ q.r (f x) (f x') := hr _ _ _ _ (hf x) (hf x')
  let F := Quotient.map f (fun x x' ↦ (hd x x').mp)
  have he (x y) (h : G x y) : F (Quotient.mk p x) = Quotient.mk q y :=
    Quotient.sound ((hr _ _ _ _ (hf x) h).mp (p.refl x))
  have hi : Function.Injective F := by
    intro a b
    induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    exact fun h ↦ Quotient.sound ((hd x y).mpr (Quotient.exact h))
  have hs : Function.Surjective F := by
    intro b
    induction b using Quotient.inductionOn with | _ y =>
    obtain ⟨x,hx⟩ := hb y
    exact ⟨_,he _ _ hx⟩
  refine ⟨Equiv.ofBijective F ⟨hi,hs⟩,he,fun e hh ↦ ?_⟩
  apply Equiv.ext
  intro a
  induction a using Quotient.inductionOn with | _ x =>
  exact hh _ _ (hf x)

namespace KernelForm
variable {ε : ℂ} {o : Bool} {I : V →ₗ⋆[ℂ] V}

def congruence (ε : ℂ) (o : Bool) (I : V →ₗ⋆[ℂ] V) : Setoid (KernelForm ε o I) where
  r B B' := ∃ e : V ≃ₗ[ℂ] V, Intertwines I I e.toLinearMap ∧
    ∀ x y, B'.form (e x) (e y) = B.form x y
  iseqv := by
    refine ⟨fun B ↦ ⟨LinearEquiv.refl ℂ V,fun _ ↦ rfl,fun _ _ ↦ rfl⟩,?_,?_⟩
    · rintro B B' ⟨e,he,hb⟩
      refine ⟨e.symm,fun v ↦ e.injective ?_,fun x y ↦ ?_⟩
      · change e (I (e.symm v)) = e (e.symm (I v))
        rw [← show I (e (e.symm v)) = e (I (e.symm v)) from he _,e.apply_symm_apply,e.apply_symm_apply]
      · rw [← hb,e.apply_symm_apply,e.apply_symm_apply]
    · rintro B B' B'' ⟨e,he,hb⟩ ⟨f,hf,hc⟩
      exact ⟨e.trans f,hf.comp he,fun x y ↦ (hc _ _).trans (hb x y)⟩

end KernelForm

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {X : Module.End ℂ (U × V × W)} {l : ℕ}

/-- All points of ambient orbits meeting the induction family in a nonempty
relatively open set, with the whole middle orbit as in Definition A.1. -/
def Induced (C : ClassicalSpace V) (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (H : ClassicalSpace (U × V × W)) (N : Module.End ℂ V) :=
  {X | OpenOrbit H X (family C D H {N' | RealOrbit C N N'})}

def inducedOrbits (C : ClassicalSpace V) (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (H : ClassicalSpace (U × V × W)) (N : Module.End ℂ V) :
    Setoid (Induced C D H N) where
  r X Y := RealOrbit H X.val Y.val
  iseqv := ⟨fun _ ↦ .refl _ _,fun h ↦ h.symm,fun h k ↦ h.trans k⟩

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem induced_real (hn : RealElement C N) (he : N^l = 0) (hx : X ∈ Induced C D H N) :
    RealElement H X ∧ X^(l+2) = 0 := by
  obtain ⟨Y,hy,_,hg⟩ := hx.1
  obtain ⟨hr,hk⟩ := family_real (fun _ h ↦ h) hn he hy
  exact ⟨hg.symm.realElement hr,hg.symm.nilpotent hk⟩

end BMSZ.Orbit.Parabolic
