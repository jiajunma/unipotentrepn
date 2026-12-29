import CombUnipotent.Analysis.NativeRadial
import CombUnipotent.Analysis.SphericalRootsCharacter

/-!
# Bounded steps in the preimage of the closed Cartan ball

Each element of a native classical cover is a product of two
compact factors and a positive power of a member of a fixed
compact set. The exponent is at most one plus the Cartan mass.
No continuous choice of a lift of the Cartan subgroup is needed.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Positive.ClassicalRoots

variable (A : ClassicalGroup)

theorem radial_continuous : Continuous A.native.model.torus := by
  have := A.native.model.count
  have := A.native.model.compact
  exact (axis_cont A.native.model.presentation.chart).congr A.native.model.axis_eq

theorem radial_add (u v : Coord A.sig.rank) :
    A.native.model.torus (u + v) = A.native.model.torus u * A.native.model.torus v := by
  have := A.native.model.count
  have := A.native.model.compact
  rw [← A.native.model.axis_eq,← A.native.model.axis_eq,← A.native.model.axis_eq]
  exact congrArg Subtype.val (axis_add A.native.model.presentation.chart u v)

theorem radial_pow (t : Coord A.sig.rank) (n : ℕ) :
    A.native.model.torus (n • t) = A.native.model.torus t ^ n := by
  induction n with
  | zero =>
    rw [zero_smul,pow_zero]
    have h := A.radial_add 0 0
    rw [zero_add] at h
    exact (mul_eq_left.mp h.symm)
  | succ n ih => rw [succ_nsmul,A.radial_add,ih,pow_succ]

theorem compact_steps :
    ∃ D : Set A.G, IsCompact D ∧ ∀ g : A.G, ∃ (k x l : A.G) (n : ℕ),
      k ∈ D ∧ x ∈ D ∧ l ∈ D ∧ 0 < n ∧ (n : ℝ) ≤ mass (A.native.coord g) + 1 ∧
      g = k * x ^ n * l := by
  have := A.native.compact
  let B := Metric.closedBall (0 : Coord A.sig.rank) 1
  let K : Set A.G := A.native.K
  let D := A.native.cover.proj ⁻¹' (A.native.model.torus '' B)
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr A.native.compact
  have hD : IsCompact D := A.native.cover.proper.isCompact_preimage
    ((isCompact_closedBall _ _).image A.radial_continuous)
  refine ⟨K ∪ D,hK.union hD,fun g ↦ ?_⟩
  let t := A.native.coord g
  let n := ⌊mass t⌋₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : mass t < (n : ℝ) := by
    simpa only [n,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (mass t)
  let u := (n : ℝ)⁻¹ • t
  have hu : u ∈ B := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have ht : ‖t‖ ≤ mass t := (pi_norm_le_iff_of_nonneg (mass_nonneg _)).mpr
      fun i ↦ by rw [Real.norm_eq_abs]; exact coord_le_mass _ _
    rw [show u = (n : ℝ)⁻¹ • t from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    exact (inv_mul_le_iff₀ hp).mpr (by rw [mul_one];exact ht.trans hm.le)
  obtain ⟨x,hx⟩ := A.native.cover.onto (A.native.model.torus u)
  have he : A.native.cover.proj (x ^ n) = A.native.model.torus t := by
    rw [map_pow,hx,← A.radial_pow,← Nat.cast_smul_eq_nsmul ℝ n u]
    rw [show u = (n : ℝ)⁻¹ • t from rfl,smul_inv_smul₀ hp.ne']
  obtain ⟨k,l,hkl⟩ := A.compact_factors g (x ^ n) he
  refine ⟨k,x,l,n,Or.inl k.prop,Or.inr ⟨u,hu,hx.symm⟩,Or.inl l.prop,hn,?_,hkl⟩
  simpa only [n,Nat.cast_add,Nat.cast_one] using
    add_le_add_left (Nat.floor_le (mass_nonneg t)) 1

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
