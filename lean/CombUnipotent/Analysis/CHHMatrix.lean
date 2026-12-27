import CombUnipotent.Analysis.WeakRegular
import CombUnipotent.Analysis.RegularPacketProof
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Compact tests for weak containment

The dual space of a finite matrix of continuous functions will serve as
a source of translation operators with compact propagation.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]
  {D : Set G} [CompactSpace D] {r : ℕ}
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {τ : Action G Q}

abbrev Test {G : Type*} [TopologicalSpace G] (D : Set G) (r : ℕ) :=
  Fin r → Fin r → C(D,ℂ)

abbrev DualTest {G : Type*} [TopologicalSpace G] (D : Set G) [CompactSpace D] (r : ℕ) :=
  Test D r →L[ℂ] ℂ

def Hermitian (L : DualTest D r) : Prop :=
  ∀ M N : Test D r, (∀ i j (g h : D), (g:G)⁻¹ = h → M i j g = star (N j i h)) →
    L M = star (L N)

def Good (f : Fin r → G → ℂ) : Prop :=
  ∀ i, Continuous (f i) ∧ HasCompactSupport (f i)

def regular (D : Set G) (dg : Measure G) [dg.IsHaarMeasure] {f h : Fin r → G → ℂ}
    (hf : Good f) (hh : Good h) : Test D r :=
  fun i j ↦ ⟨fun g ↦ regCoeff dg (f i) (h j) g,
    (regCoeff_continuous dg (hf i) (hh j)).comp continuous_subtypeVal⟩

def matrix (D : Set G) (τ : Action G Q) (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (u v : Fin r → Q) : Test D r :=
  fun i j ↦ ⟨fun g ↦ coeff τ (u i) (v j) g,
    (continuous_const.inner (hτ (v j))).comp continuous_subtypeVal⟩

def packet (D : Set G) (dg : Measure G) [dg.IsHaarMeasure] (R : Packet G r) : Test D r :=
  fun i j ↦ ⟨fun g ↦ R.entry dg i j g,
    (R.entry_continuous dg i j).comp continuous_subtypeVal⟩

def Symmetric (D : Set G) : Prop := ∀ g ∈ D, g⁻¹ ∈ D

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [TopologicalSpace G] in
theorem coeff_star (τ : Action G Q) (u v : Q) (g : G) :
    coeff τ u v g = star (coeff τ v u g⁻¹) := by
  rw [coeff,coeff,← starRingEnd_apply,inner_conj_symm,← (τ g).inner_map_map (τ g⁻¹ u) v]
  change _ = ⟪(τ g * τ g⁻¹) u, τ g v⟫_ℂ
  rw [← map_mul,mul_inv_cancel,map_one]
  rfl

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem reg_star (dg : Measure G) [dg.IsHaarMeasure] {f h : G → ℂ} (g : G) :
    regCoeff dg f h g = star (regCoeff dg h f g⁻¹) := by
  rw [regCoeff,regCoeff,← starRingEnd_apply,← integral_conj]
  rw [← integral_mul_left_eq_self (fun x ↦ star (f x) * h (g⁻¹ * x)) g]
  simp [mul_comm]

end BMSZ.Analysis.Positive.CHH
