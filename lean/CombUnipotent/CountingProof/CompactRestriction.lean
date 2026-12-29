import CombUnipotent.CountingProof.CompactAction

/-! # The determinant square-root cover on the compact subgroup

Restriction of the full group law to the compact embedding is
coordinatewise multiplication. The identification is a topological
embedding onto the entire inverse image of the compact subgroup.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

open Topology

variable {n : ℕ}

def compactSheets (n : ℕ) : Subgroup (CompactMatrix n × ℂˣ) :=
  let z : CompactMatrix n × ℂˣ →* ℂ := (Units.coeHom ℂ).comp (MonoidHom.snd _ _)
  let d : CompactMatrix n × ℂˣ →* ℂ :=
    Matrix.detMonoidHom.comp ((Matrix.unitaryGroup (Fin n) ℂ).subtype.comp (MonoidHom.fst _ _))
  (z * z).eqLocus d

theorem mem_compactSheets (a : CompactMatrix n × ℂˣ) :
    a ∈ compactSheets n ↔ a.2.val ^ 2 = a.1.val.det := by
  rw [pow_two]
  rfl

def compactLift (n : ℕ) : compactSheets n →* Mp n where
  toFun x := ⟨compactAction n x.val.1, x.val.2.val, by
    rw [compact_base]
    exact (mem_compactSheets _).mp x.property⟩
  map_one' := half_ext (map_one (compactAction n)) rfl
  map_mul' x y := by
    apply half_ext (map_mul (compactAction n) x.val.1 y.val.1)
    change (x.val.2 * y.val.2).val =
      x.val.2.val * y.val.2.val *
      multiplier (compactAction n x.val.1).val (compactAction n y.val.1).val
    rw [compact_multiplier, mul_one, Units.val_mul]

theorem compactLift_projection (x : compactSheets n) :
    project _ (compactLift n x) = compactAction n x.val.1 := rfl

theorem compactLift_value (x : compactSheets n) : (compactLift n x).value = x.val.2.val := rfl

theorem compactLift_embedding (n : ℕ) : IsEmbedding (compactLift n) := by
  have h : IsEmbedding (coordinates (symp n) ∘ compactLift n) :=
    ((compact_embedding n).toIsEmbedding.prodMap Units.isEmbedding_val₀).comp
      IsEmbedding.subtypeVal
  exact IsEmbedding.of_comp ((coordinates_embedding _).continuous_iff.mpr h.continuous)
    (coordinates_embedding _).continuous h

theorem compactLift_range (x : Mp n) :
    x ∈ (compactLift n).range ↔ project _ x ∈ (compactAction n).range := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.val.1, rfl⟩
  · rintro ⟨A, e⟩
    let z := Units.mk0 x.value (value_ne x)
    have he : (A, z) ∈ compactSheets n := by
      apply (mem_compactSheets _).mpr
      change x.value ^ 2 = A.val.det
      rw [← compact_base, e]
      exact x.square
    exact ⟨⟨(A, z), he⟩, half_ext e rfl⟩

theorem compactLift_closed (n : ℕ) : IsClosedEmbedding (compactLift n) := by
  refine ⟨compactLift_embedding n, ?_⟩
  have hr : Set.range (compactLift n) =
      (project (symp n)) ⁻¹' ((compactAction n).range : Set (symp n)) :=
    Set.ext fun x ↦ compactLift_range x
  rw [hr]
  exact (compact_image n).isClosed.preimage (project_cont _)

end BMSZ.Counting.Metaplectic
