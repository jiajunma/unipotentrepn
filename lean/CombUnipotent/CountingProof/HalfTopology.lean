import CombUnipotent.CountingProof.HalfKernel

/-! # The covering topology

Use the subspace topology of pairs of a group element and its square
root. Over a closed subgroup the resulting space is locally compact
and second countable. The quotient by the central sign therefore gives
a covering map in the original matrix topology.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

open Topology

variable {S : Subgroup (group s)}

def coordinates (S : Subgroup (group s)) (x : Half S) : S × ℂ := (x.point, x.value)

instance halfTopology : TopologicalSpace (Half S) :=
  TopologicalSpace.induced (coordinates S) inferInstance

theorem coordinates_embedding (S : Subgroup (group s)) : IsEmbedding (coordinates S) := by
  refine IsEmbedding.induced ?_
  intro x y h
  exact half_ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem coordinates_closed (S : Subgroup (group s)) : IsClosedEmbedding (coordinates S) := by
  refine ⟨coordinates_embedding S, ?_⟩
  have e : Set.range (coordinates S) = {p : S × ℂ | p.2 ^ 2 = base p.1.val} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact x.square
    · intro h
      exact ⟨⟨p.1, p.2, h⟩, rfl⟩
  rw [e]
  exact isClosed_eq (continuous_snd.pow 2)
    ((base_cont s).comp (continuous_subtypeVal.comp continuous_fst))

theorem project_cont (S : Subgroup (group s)) : Continuous (project S) :=
  (coordinates_embedding S).continuous.fst

theorem value_cont (S : Subgroup (group s)) : Continuous (Half.value (S := S)) :=
  (coordinates_embedding S).continuous.snd

theorem points_cont (S : Subgroup (group s)) :
    Continuous fun x : Half S ↦ (project S x).val :=
  continuous_subtypeVal.comp (project_cont S)

theorem half_cont {E : Type*} [TopologicalSpace E] {f : E → Half S}
    (hp : Continuous fun t ↦ project S (f t)) (hv : Continuous fun t ↦ (f t).value) :
    Continuous f :=
  (coordinates_embedding S).continuous_iff.mpr (hp.prodMk hv)

instance halfTopologicalGroup : IsTopologicalGroup (Half S) where
  continuous_mul := by
    refine half_cont ?_ ?_
    · exact ((project_cont S).comp continuous_fst).mul ((project_cont S).comp continuous_snd)
    · exact (((value_cont S).comp continuous_fst).mul ((value_cont S).comp continuous_snd)).mul
        (multiplier_cont ((points_cont S).comp continuous_fst)
          ((points_cont S).comp continuous_snd))
  continuous_inv := by
    refine half_cont (project_cont S).inv ?_
    exact ((value_cont S).mul (multiplier_cont (points_cont S).inv (points_cont S))).inv₀
      (fun x ↦ mul_ne_zero (value_ne x) (multiplier_ne _ _))

instance halfHausdorff : T2Space (Half S) := (coordinates_embedding S).t2Space

theorem half_second_countable (S : Subgroup (group s)) : SecondCountableTopology (Half S) := by
  let : SecondCountableTopology (group s) := second_countable s
  let : SecondCountableTopology S :=
    inferInstanceAs (SecondCountableTopology (S : Set (group s)))
  exact (coordinates_embedding S).secondCountableTopology

theorem half_locally_compact (hS : IsClosed (S : Set (group s))) :
    LocallyCompactSpace (Half S) := by
  let : LocallyCompactSpace (group s) := locally_compact s
  let : LocallyCompactSpace S := hS.locallyCompactSpace
  exact (coordinates_closed S).locallyCompactSpace

theorem projection_covering (hS : IsClosed (S : Set (group s))) :
    IsCoveringMap (project S) := by
  let : LocallyCompactSpace (group s) := locally_compact s
  let : LocallyCompactSpace S := hS.locallyCompactSpace
  let : LocallyCompactSpace (Half S) := half_locally_compact hS
  let : SecondCountableTopology (Half S) := half_second_countable S
  exact covering_of_finite _ (project_cont S) (project_onto S) (project_finite S)

end BMSZ.Counting.Metaplectic
