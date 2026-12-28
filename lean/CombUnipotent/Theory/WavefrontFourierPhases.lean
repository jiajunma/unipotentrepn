import CombUnipotent.Theory.WavefrontFourierEquiv

/-! # Nondegeneracy on the two real integration spaces -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (hp : Isotropic C P)

def restrictPhase (S : Submodule ℝ (Chart V)) (A : Module.End ℝ (Chart V)) :
    S →ₗ[ℝ] S →ₗ[ℝ] ℝ :=
  (llcomp ℝ S (Chart V) ℝ).flip S.subtype |>.comp (tracePhase.comp (A.comp S.subtype))

def leviPhase : realBlocks hp →ₗ[ℝ] realBlocks hp →ₗ[ℝ] ℝ :=
  restrictPhase (realBlocks hp) LinearMap.id

def radicalPhase (C : ClassicalSpace V) (P : Submodule ℂ V) :
    realRadical C P →ₗ[ℝ] realRadical C P →ₗ[ℝ] ℝ :=
  restrictPhase (realRadical C P) (cartanOnChart C)

theorem leviPhase_right : ∀ y, (∀ x, leviPhase hp x y = 0) → y = 0 := by
  intro y hy
  apply Subtype.ext
  by_contra hn
  have h : tracePhase (cartanOnChart C y.val) y.val < 0 :=
    cartan_negative (x := y.val) y.prop.1 hn
  exact h.ne (hy ⟨_,cartan_block hp y.prop⟩)

theorem radicalPhase_right (C : ClassicalSpace V) (P : Submodule ℂ V) :
    ∀ y, (∀ x, radicalPhase C P x y = 0) → y = 0 := by
  intro y hy
  apply Subtype.ext
  by_contra hn
  exact (cartan_negative (radical_lie y.prop) hn).ne (hy y)

theorem levi_frequency :
    ∃ u : realBlocks hp ≃L[ℝ] realBlocks hp,
      ∀ x y, 2 * Real.pi * inner ℝ x (u y) = leviPhase hp x y :=
  frequency (E := realBlocks hp) (leviPhase hp) (leviPhase_right hp)

theorem radical_frequency (C : ClassicalSpace V) (P : Submodule ℂ V) :
    ∃ u : realRadical C P ≃L[ℝ] realRadical C P,
      ∀ x y, 2 * Real.pi * inner ℝ x (u y) = radicalPhase C P x y :=
  frequency (E := realRadical C P) (radicalPhase C P) (radicalPhase_right C P)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
