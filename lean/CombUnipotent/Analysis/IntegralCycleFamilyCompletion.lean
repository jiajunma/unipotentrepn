import CombUnipotent.Analysis.IntegralCycleFamilyWeakActual
import CombUnipotent.Analysis.StarGenerationTransfer

/-! # Marked classes under a change of smooth completion -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak

variable {V K G X Y I : Type} [AddCommGroup V] [Module ℂ V]
  {C : Moment.Associated.{0} (Poly V) K MarkedCycle}

theorem same_value {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module (Poly V) M] [Module (Poly V) N] {u : K → M →+ M} {v : K → N →+ N}
    (h : C.valid u) (e : M ≃ₗ[Poly V] N) (he : ∀ k x, e (u k x) = v k (e x)) :
    C.valid v ∧ C.value v = C.value u := by
  obtain ⟨hv,h₁⟩ := Moment.Associated.of_surjection (t := v) h e.toLinearMap e.surjective he
  have h₂ : ∀ k y, e.symm (v k y) = u k (e.symm y) := by
    intro k y
    apply e.injective
    rw [he,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact ⟨hv,h₁.antisymm
    (Moment.Associated.of_surjection (t := u) hv e.symm.toLinearMap e.symm.surjective h₂).2⟩

variable [Group G] [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [Fintype I] {P : Paths V G I} {i : K →* G} {dk : Measure K}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {t : G →* (X →L[ℂ] X)} {r : G →* (Y →L[ℂ] Y)} {p : X →L[ℂ] Y}
  {w : MarkedCycle}

/-- For two completions with the same compact finite vectors, transport
the actual compact action on the associated graded. The domain conditions
on the new completion are retained. -/
theorem computes (h : Layers.Computes P dk i C t w) (hr : Layers.Admits dk i r)
    (b : Moment.Differential P r) (hp : Function.Injective p)
    (he : ∀ g x, p (t g x) = r g (p x))
    (hfin : ∀ y, FiniteOrbit i r y → y ∈ Set.range p) :
    Layers.Computes P dk i C r w := by
  have := hr.group
  have := hr.dual
  obtain ⟨_,F,hf,hv,rfl⟩ := h
  obtain ⟨d,hd⟩ := hf.differential
  have hb (c x) : p.toLinearMap (F.act c x) = b.act c (p.toLinearMap x) := by
    rw [← hd]
    exact d.intertwines_act p he b c x
  have := hf.good
  have hg : Layers.Good P i r (F.image _ _ hb) := by
    refine ⟨fun y ↦ by rw [map_one]; rfl,fun g l y ↦ by rw [map_mul]; rfl,
      ⟨b,rfl⟩,?_,?_,?_,F.image_finite _ _ hb⟩
    · rintro n k _ ⟨x,hx,rfl⟩
      exact ⟨_,hf.stable n k x hx,he _ _⟩
    · intro n
      have := hf.finite n
      change FiniteDimensional ℂ ((F.space n).map p.toLinearMap)
      infer_instance
    · intro y hy
      obtain ⟨x,rfl⟩ := hfin y hy
      obtain ⟨n,hn⟩ := hf.exhaustive x (finiteOrbit_reflect hp he hy)
      exact ⟨n,x,hn,rfl⟩
  let m := F.maps _ _ hb
  let e := LinearEquiv.ofBijective m.induced
    ⟨Layers.injective_image hb hp,F.onto_image _ _ hb⟩
  exact ⟨hr,_,hg,same_value hv e (m.equivariant hf hg (fun k ↦ he (i k)))⟩

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
