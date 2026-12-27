import CombUnipotent.Analysis.SphericalUpperOrbit
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Open-cell inputs in group and matrix coordinates

The compact centralizer preserves the positive nilradical. The negative
unipotent part has a unit triangular principal block in a height ordering.
These assumptions suffice to deduce the projected determinant condition.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open Matrix MeasureTheory Topology RootDensity

variable {G L E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} [LocallyCompactSpace B]
  {D : ANCoordinates B K} {R : Signature} {a : Coord R.rank → G}
  {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [LinearOrder m]
  (A : Adjoint B K R a ι m)

namespace Adjoint

def projected (x : G) := A.frameᵀ * (A.rep x * A.frame)

theorem compact_block (k : K) (V : Matrix m m ℝ) (hv : A.rep k * A.frame = A.frame * V) :
    |V.det| = 1 := by
  have he := VolumeFrame.isometry _ (A.orthogonal k) A.frame
  rw [hv, VolumeFrame.change] at he
  have hu := VolumeFrame.ortho _ A.unit
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  apply mul_right_cancel₀ hu.ne'
  rw [he, one_pow, one_mul]

/-- The ordering convention is chosen so the projected unipotent block
is upper triangular. Reversing a height order gives the other convention. -/
theorem projected_det (x : G) (k : K) (V : Matrix m m ℝ)
    (hv : A.rep k * A.frame = A.frame * V)
    (ht : (A.projected x).IsUpperTriangular) (hd : ∀ i, A.projected x i i = 1) :
    |(A.projected (x*k)).det| = 1 := by
  have he : A.projected (x*k) = A.projected x * V := by
    rw [projected, map_mul, Matrix.mul_assoc, hv, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc A.frameᵀ (A.rep x)]
    rfl
  rw [he, det_mul, abs_mul, A.compact_block k V hv, det_of_isUpperTriangular ht]
  simp only [hd, Finset.prod_const_one, abs_one, one_mul]

end Adjoint

variable [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology B] [SecondCountableTopology L]
  [T2Space L] [T2Space G]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {A} {dg : Measure G} [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (db : Measure B) [db.IsHaarMeasure] (dl : Measure L) [dl.IsHaarMeasure]

namespace Bruhat

/-- L models the opposite nilpotent group times the compact centralizer.
The root coordinates are required to give its right Haar measure. The
larger open-cell formula for G follows by invariance. -/
structure Coordinates (D : ANCoordinates B K) (A : Adjoint B K R a ι m)
    (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (dg : Measure G) (dl : Measure L) where
  positive : A.PositiveRoots
  seed : Seed D E
  roots : List (Root seed)
  reduced : regular seed.r roots
  terminal : Measure G
  probability : IsProbabilityMeasure terminal
  compact : ∀ᵐ x ∂terminal, x ∈ K
  i : L →* G
  cont : Continuous i
  embedding : IsOpenEmbedding (Orbit.coordinate B i)
  full : ∀ᵐ x ∂dg, x ∈ Set.range (Orbit.coordinate B i)
  product : chain terminal roots = dl.map (fun x ↦ (i x)⁻¹)
  stable : ∀ t y, ∃ z, i z = a t * i y * (a t)⁻¹
  factors : ∀ y, ∃ (x : G) (k : K) (V : Matrix m m ℝ),
    i y = x * k ∧ A.rep k * A.frame = A.frame * V ∧
    (A.projected x).IsUpperTriangular ∧ ∀ j, A.projected x j j = 1

variable {dl}

def Coordinates.cell (O : Coordinates D A E dg dl) : Cell D A E dg db where
  positive := O.positive
  seed := O.seed
  roots := O.roots
  reduced := O.reduced
  terminal := O.terminal
  probability := O.probability
  compact := O.compact
  haar := by
    rw [O.product]
    exact Orbit.open_haar dg db dl O.i O.embedding O.full O.cont
  cell := Set.range O.i
  support := by
    rw [O.product]
    have hm : MeasurableEmbedding (fun x ↦ (O.i x)⁻¹) := by
      simpa only [Function.comp_def, Orbit.coordinate, Subgroup.coe_one, one_mul]
        using O.embedding.measurableEmbedding.comp (measurableEmbedding_prod_mk_right (1 : B))
    apply hm.ae_map_iff.mpr
    exact ae_of_all _ (fun x ↦ ⟨x⁻¹, map_inv _ _⟩)
  stable := by
    rintro t _ ⟨y, rfl⟩
    exact O.stable t y
  minor := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x,k,V,he,hv,ht,hd⟩ := O.factors y⁻¹
    change |(A.projected (O.i y)⁻¹).det| = 1
    rw [← map_inv, he]
    exact A.projected_det x k V hv ht hd

end Bruhat
end BMSZ.Analysis.Positive
