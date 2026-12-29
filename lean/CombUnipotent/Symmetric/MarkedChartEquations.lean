import CombUnipotent.Symmetric.MarkedClassCoordinates
import CombUnipotent.Symmetric.MarkedOrdinary
import CombUnipotent.Symmetric.MarkedGenuine
import CombUnipotent.Symmetric.MarkedCrossWeight

/-! # The three class tests in numbered coordinates -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.FiniteIrrep
attribute [local instance 100] LieRing.ofAssociativeRing

theorem tensor_in_chart {G H : Type} [Group G] [Group H] [IsMulCommutative H] (f : H ≃* G)
    (p q : IrrepClasses G) (T : G →* ℂ) (L : H →* ℂ) (ht : T.comp f.toMonoidHom = L) :
    classTensor p q T ↔ FiniteIrrep.coordinates f q = FiniteIrrep.coordinates f p * L := by
  letI := f.isMulCommutative.mp (inferInstance : IsMulCommutative H)
  rw [← ht]
  unfold classTensor
  exact (all_tensor_iff p q T).trans
    (transport_translation_iff f (FiniteIrrep.characterEquiv G p)
      (FiniteIrrep.characterEquiv G q) T)

theorem differential_in_chart {G H : Type} [Group G] [Group H] [IsMulCommutative H] (f : H ≃* G)
    {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ V) {x : Marked n}
    {u : Bool} (e : x.motions u → G) (d : Dual ℂ (diagonalLie B)) (p : IrrepClasses G)
    (P : (H →* ℂ) → Prop)
    (h : ∀ χ : G →* ℂ, HasCartanDifferential B e χ d ↔ P (χ.comp f.toMonoidHom)) :
    classDerivative B e p d ↔ P (FiniteIrrep.coordinates f p) := by
  letI := f.isMulCommutative.mp (inferInstance : IsMulCommutative H)
  exact (all_coefficients_iff B e d p).trans (h (FiniteIrrep.characterEquiv G p))

theorem value_in_chart {G H : Type} [Group G] [Group H] [IsMulCommutative H] (f : H ≃* G)
    (p : IrrepClasses G) (z : G) (k : H) (hz : f k = z) (c : ℂ) :
    classValue p z c ↔ FiniteIrrep.coordinates f p k = c := by
  letI := f.isMulCommutative.mp (inferInstance : IsMulCommutative H)
  rw [← hz]
  exact all_values_iff p (f k) c

theorem arrange_tensor_iff {n : ℕ} (a : S n) {H : Type} [Group H] (χ T : (Fin n → ℤ) → H →* ℂ) :
    (∀ ν β, χ (ν + β) = χ ν * T (arrange a β)) ↔ ∀ μ b, χ ((arrange a).symm (μ + b)) = χ ((arrange a).symm μ) * T b := by
  constructor
  · intro h μ b
    simpa only [map_add, AddEquiv.apply_symm_apply] using
      h ((arrange a).symm μ) ((arrange a).symm b)
  · intro h ν β
    simpa only [← map_add, AddEquiv.symm_apply_apply] using
      h (arrange a ν) (arrange a β)

theorem arrange_test_iff {n : ℕ} (a : S n) {Y : Type*} (χ : (Fin n → ℤ) → Y)
    (P : (Fin n → ℤ) → Y → Prop) :
    (∀ ν, P (arrange a ν) (χ ν)) ↔ ∀ μ, P μ (χ ((arrange a).symm μ)) := by
  constructor
  · intro h μ
    simpa using h ((arrange a).symm μ)
  · intro h ν
    simpa using h (arrange a ν)

theorem arrange_scalar_iff {n : ℕ} (a : S n) {H : Type} [Group H] (χ : (Fin n → ℤ) → H →* ℂ)
    (k : H) (c : ℂ) :
    (∀ ν, χ ν k = c) ↔ ∀ μ, χ ((arrange a).symm μ) k = c := by
  constructor
  · intro h μ
    exact h ((arrange a).symm μ)
  · intro h ν
    simpa only [AddEquiv.symm_apply_apply] using h (arrange a ν)

theorem arrange_character {G H : Type} [Group G] [Group H] [IsMulCommutative H] (f : H ≃* G)
    {n : ℕ} (a : S n) (Γ : (Fin n → ℤ) → IrrepClasses G) (ν : Fin n → ℤ) :
    Equiv.arrowCongr (arrange a).toEquiv (FiniteIrrep.coordinates f) Γ (arrange a ν) = FiniteIrrep.coordinates f (Γ ν) := by
  change FiniteIrrep.coordinates f (Γ ((arrange a).symm (arrange a ν))) =
    FiniteIrrep.coordinates f (Γ ν)
  rw [AddEquiv.symm_apply_apply]

theorem arrange_line_class {G H : Type} [Group G] [Group H] [IsMulCommutative H] (f : H ≃* G)
    {n : ℕ} (a : S n) (χ : (Fin n → ℤ) → H →* ℂ) (ν : Fin n → ℤ) :
    (Equiv.arrowCongr (arrange a).toEquiv (FiniteIrrep.coordinates f)).symm χ ν = (FiniteIrrep.line ((χ (arrange a ν)).comp f.symm.toMonoidHom)).classOf := by
  letI := f.isMulCommutative.mp (inferInstance : IsMulCommutative H)
  exact FiniteIrrep.coordinates_symm f (χ (arrange a ν))

theorem arrange_action {G H : Type} [Group G] [Group H] [IsMulCommutative H] (f : H ≃* G) {n : ℕ}
    (a : S n) (Γ : (Fin n → ℤ) → IrrepClasses G) (ν : Fin n → ℤ) (P : FiniteIrrep G)
    (h : P.classOf = Γ ν) (y : H) (v : P.V) :
    P.act (f y) v = Equiv.arrowCongr (arrange a).toEquiv (FiniteIrrep.coordinates f) Γ (arrange a ν) y • v := by
  change P.act (f y) v =
    FiniteIrrep.coordinates f (Γ ((arrange a).symm (arrange a ν))) y • v
  rw [AddEquiv.symm_apply_apply, ← h]
  exact FiniteIrrep.coordinates_apply f P y v

end BMSZ.Counting.Symmetric.Marked.Cartan
