import CombUnipotent.Howe.OppositeCover
import CombUnipotent.AC.Full

/-!
# The opposite-space polarization and the factor of i

Scale both chart maps by i after exchanging them. Their two products
therefore change sign. The scale fixes the differential operators
when the sign of d is reversed.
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

open Complex (I)

variable (Z : Model s t α β b)

def exchangeIndex := P.swapEquiv Q Z.chart.dual

include Z in
theorem exchange_dual : Q.opposite.IsHoweDual P :=
  ⟨Z.chart.dual.symm.ε_eq,Z.chart.dual.symm.d_eq⟩

theorem exchange_index (z : ι → ℂ) : Z.exchangeIndex (β z) = α z := (Z.chart.adj z).symm

theorem exchange_polarized (f : W →ₗ[ℂ] V) :
    Z.exchangeIndex f ∈ Q.opposite.polarization P ↔ f ∈ P.polarization Q :=
  P.bilAdjoint_mem_opposite_iff Q Z.chart.dual f

theorem exchange_creation (f : W →ₗ[ℂ] V) :
    Z.exchangeIndex f ∈ Q.opposite.creation P ↔ f ∈ P.creation Q := by
  rw [mem_creation_iff_eigen,mem_creation_iff_eigen]
  have he : Q.opposite.homL P (Z.exchangeIndex f) = Z.exchangeIndex (P.homL Q f) :=
    (P.bilAdjoint_homL Q Z.chart.dual f).symm
  rw [he,← map_smul,Z.exchangeIndex.injective.eq_iff]

include Z in
theorem exchange_chart : Chart Q.opposite P (I • β) (I • α) := by
  refine ⟨Z.exchange_dual,fun z ↦ ?_,fun x y h ↦ ?_,fun z ↦ ?_⟩
  · rw [LinearMap.smul_apply,← Z.exchange_index]
    exact Submodule.smul_mem _ _ ((Z.exchange_polarized _).mpr (Z.chart.polarized z))
  · rw [LinearMap.smul_apply,LinearMap.smul_apply,← Z.exchange_index,← Z.exchange_index] at h
    exact Z.chart.injective (Z.exchangeIndex.injective (smul_right_injective _ Complex.I_ne_zero h))
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,Z.chart.adj,
    P.opposite_bilAdjoint_bilAdjoint Q Z.chart.dual]

include Z in
theorem exchange_onto : LinearMap.range (I • α) = Q.opposite.polarization P := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    exact Z.exchange_chart.polarized z
  intro f hf
  obtain ⟨g,rfl⟩ := Z.exchangeIndex.surjective f
  have h := (Z.exchange_polarized g).mp hf
  rw [← Z.onto] at h
  obtain ⟨z,rfl⟩ := h
  exact ⟨I⁻¹ • z,by rw [LinearMap.smul_apply,map_smul,smul_inv_smul₀ Complex.I_ne_zero,
    Z.exchange_index]⟩

end BMSZ.AC.Model
