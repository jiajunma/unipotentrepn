import CombUnipotent.Analytic.Strings
import CombUnipotent.Analytic.Exponential

/-! # Integrality, changes of representative and generation -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module
variable {L : Type*} [LieRing L] {h e f : L}
open scoped Real

/-- Integrality for an arbitrary finite-dimensional complex Lie algebra. The last nonzero raising iterate is primitive. -/
theorem integral_weight [LieAlgebra ℂ L] [FiniteDimensional ℂ L] (t : IsSl2Triple h e f) {v : L}
    (hv : v ≠ 0) {a : ℂ} (ha : ⁅h, v⁆ = a • v) :
    ∃ n : ℤ, a = (n : ℂ) := by
  let E := toEnd ℂ L L e
  let T := toEnd ℂ L L h - a • (1 : Module.End ℂ L)
  have hz : ∃ i : ℕ, (E ^ i) v = 0 := by
    apply nilpotent_detection L T (fun i => (E ^ i) v) 2 (by norm_num)
    intro i
    change ⁅h, (E ^ i) v⁆ - a • (E ^ i) v = ((i : ℂ) * 2) • (E ^ i) v
    rw [t.lie_h_pow_toEnd_e ha i]
    module
  obtain ⟨i, hi, his⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (show (E ^ 0) v ≠ 0 by simpa using hv) hz
  rw [pow_succ'] at his
  have p : t.HasPrimitiveVectorWith ((E ^ i) v) (a + 2 * (i : ℂ)) := by
    constructor
    · exact hi
    · exact t.lie_h_pow_toEnd_e ha i
    · exact his
  obtain ⟨m, hm⟩ := p.exists_nat
  refine ⟨(m : ℤ) - 2 * i, ?_⟩
  push_cast
  exact eq_sub_of_add_eq hm

theorem even_weight_vectors [LieAlgebra ℂ L] (h : L) :
    EvenWeights h ↔ ∀ v : L, v ≠ 0 → ∀ a : ℂ, ⁅h, v⁆ = a • v → ∃ n : ℤ, a = 2 * (n : ℂ) := by
  constructor
  · intro hEven v hv a he
    exact hEven a (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩)
  · intro hVec a ha
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    exact hVec v hv.2 a (Module.End.mem_eigenspace_iff.mp hv.1)

/-- A change of representative preserves the full adjoint spectrum. -/
theorem transport_weight [LieAlgebra ℂ L] (A : L ≃ₗ[ℂ] L) (ha : ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆)
    (h : L) (a : ℂ) :
    (toEnd ℂ L L (A h)).HasEigenvalue a ↔ (toEnd ℂ L L h).HasEigenvalue a := by
  constructor
  · intro he
    obtain ⟨w, hw⟩ := he.exists_hasEigenvector
    obtain ⟨v, rfl⟩ := A.surjective w
    have heq := Module.End.mem_eigenspace_iff.mp hw.1
    change ⁅A h, A v⁆ = a • A v at heq
    have hv : (toEnd ℂ L L h).HasEigenvector a v := by
      apply Module.End.hasEigenvector_iff.mpr
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · change ⁅h, v⁆ = a • v
        apply A.injective
        rw [ha, map_smul]
        exact heq
      · intro hz
        exact hw.2 (by rw [hz, map_zero])
    exact Module.End.hasEigenvalue_of_hasEigenvector hv
  · intro he
    obtain ⟨v, hv⟩ := he.exists_hasEigenvector
    have heq := Module.End.mem_eigenspace_iff.mp hv.1
    change ⁅h, v⁆ = a • v at heq
    have hw : (toEnd ℂ L L (A h)).HasEigenvector a (A v) := by
      apply Module.End.hasEigenvector_iff.mpr
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · change ⁅A h, A v⁆ = a • A v
        rw [← ha, heq, map_smul]
      · intro hz
        apply hv.2
        apply A.injective
        rw [map_zero]
        exact hz
    exact Module.End.hasEigenvalue_of_hasEigenvector hw

theorem scalar_involution {a : ℂ} (ha : ∃ n : ℤ, a = (n : ℂ)) :
    Complex.exp (π * Complex.I * a) ^ 2 = 1 := by
  obtain ⟨n, rfl⟩ := ha
  rw [pow_two, ← Complex.exp_add]
  rw [show π * Complex.I * (n : ℂ) + π * Complex.I * (n : ℂ) =
    π * Complex.I * (2 * (n : ℂ)) by ring]
  exact (exp_pi_I_iff _).mpr ⟨n, rfl⟩

theorem fixed_lie_generators [LieAlgebra ℂ L] (A : L ≃ₗ[ℂ] L) (ha : ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆)
    (s : Set L) (hs : LieSubalgebra.lieSpan ℂ L s = ⊤) (fix : ∀ x ∈ s, A x = x) :
    A = 1 := by
  apply LinearEquiv.ext
  intro x
  change A x = x
  have hx : x ∈ LieSubalgebra.lieSpan ℂ L s := by
    rw [hs]
    trivial
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy => exact fix y hy
  | zero => exact map_zero A
  | add u v _ _ hu hv => rw [map_add, hu, hv]
  | smul c u _ hu => rw [map_smul, hu]
  | lie u v _ _ hu hv => rw [ha, hu, hv]

theorem commutes_on_generators {G : Type*} [Group G] {z : G} (s : Set G)
    (hs : Subgroup.closure s = ⊤) (hz : ∀ g ∈ s, g * z = z * g) :
    z ∈ Subgroup.center G := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  have hg : g ∈ Subgroup.closure s := by rw [hs]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hz x hx
  | one => simp
  | mul x y hx hy ihx ihy => rw [mul_assoc, ihy, ← mul_assoc, ihx, mul_assoc]
  | inv x hx ih => exact (show Commute x z from ih).inv_left.eq

end BMSZ.Counting.Analytic
