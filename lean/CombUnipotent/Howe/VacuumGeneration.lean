import CombUnipotent.Howe.VacuumSpace
import CombUnipotent.AC.Full

/-!
# Every Heisenberg intertwiner is determined by the vacuum

Creation operators alone generate all the coordinate monomials.
Consequently the range of an intertwiner is precisely the Heisenberg
space of its vacuum vector, even in dimension zero.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

open MvPolynomial
variable (Z : Model s t α β b) (ρ : (W →ₗ[ℂ] V) →ₗ[ℂ] Module.End ℂ X)

theorem generation {φ : Pol ι →ₗ[ℂ] X} (h : ∀ w p, φ (Z.oscillator.op w p) = ρ w (φ p))
    (L : Submodule ℂ X) (hv : φ 1 ∈ L)
    (hu : ∀ w ∈ P.creation Q, ∀ x ∈ L, ρ w x ∈ L) (p : Pol ι) : φ p ∈ L := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show (C c : Pol ι) = c • (1 : Pol ι) by rw [← C_mul',mul_one],map_smul]
    exact L.smul_mem _ hv
  | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
  | mul_X p i hp =>
    obtain ⟨w,hw,he⟩ := Z.oscillator.coordinate Z.chart.polarized Z.chart.dual
      (LinearMap.ker_eq_bot.mpr Z.chart.injective) i
    rw [← he,h]
    exact hu w hw _ hp

theorem vacuum_range {φ : Pol ι →ₗ[ℂ] X} {v : X} (hv : φ 1 = v)
    (h : ∀ w p, φ (Z.oscillator.op w p) = ρ w (φ p)) :
    LinearMap.range φ = vacuumSpace ρ v := by
  refine le_antisymm ?_ (vacuum_minimal _ _ _ ⟨1,hv⟩ ?_)
  · rintro _ ⟨p,rfl⟩
    apply Z.generation ρ h _ _ (fun w _ ↦ vacuum_stable _ _ w) p
    rw [hv]
    exact vacuum_mem _ _
  rintro w _ ⟨p,rfl⟩
  exact ⟨_,h w p⟩

theorem vacuum_unique {φ ψ : Pol ι →ₗ[ℂ] X} (hv : φ 1 = ψ 1)
    (h : ∀ w p, φ (Z.oscillator.op w p) = ρ w (φ p))
    (k : ∀ w p, ψ (Z.oscillator.op w p) = ρ w (ψ p)) : φ = ψ := by
  let T := φ - ψ
  have e (w p) : T (Z.oscillator.op w p) = ρ w (T p) := by
    simp only [T,LinearMap.sub_apply,h,k,map_sub]
  apply sub_eq_zero.mp
  apply LinearMap.ext
  exact fun p ↦ Z.generation ρ (φ := T) e ⊥ (sub_eq_zero.mpr hv)
    (fun w _ x hx ↦ by rw [Submodule.mem_bot] at hx; rw [hx,map_zero]; exact Submodule.zero_mem _)
    p

end BMSZ.AC.Model
