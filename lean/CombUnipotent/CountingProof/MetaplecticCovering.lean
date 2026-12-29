import CombUnipotent.CountingProof.MetaplecticRange

/-! # The double cover of the symplectic block preimage

With the matrix topology on the ordinary factors the product map
is continuous and open onto a closed subgroup. Its kernel is finite.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

open Topology

theorem merge_continuous (m n : ℕ) : Continuous (mpSum m n) := by
  apply half_cont
  · exact (sympSum_cont m n).comp (((project_cont _).comp continuous_fst).prodMk
      ((project_cont _).comp continuous_snd))
  · exact ((value_cont _).comp continuous_fst).mul ((value_cont _).comp continuous_snd)

theorem merge_closed (m n : ℕ) :
    IsClosed ((mpSum m n).range : Set (Mp (m+n))) := by
  rw [merge_range_eq]
  exact (sympSum_closed m n).preimage (project_cont _)

theorem merge_finite (m n : ℕ) :
    ((mpSum m n).rangeRestrict.ker : Set (Mp m × Mp n)).Finite := by
  apply (Set.Finite.insert (1 : Mp m × Mp n)
    (Set.finite_singleton (centralSign (symp m), centralSign (symp n)))).subset
  intro x hx
  have he : (mpSum m n).rangeRestrict x = 1 := hx
  exact (merge_kernel x).mp (congrArg Subtype.val he)

theorem merge_covering (m n : ℕ) : IsCoveringMap (mpSum m n).rangeRestrict := by
  let : LocallyCompactSpace (Mp m) := half_locally_compact (symp_closed m)
  let : LocallyCompactSpace (Mp n) := half_locally_compact (symp_closed n)
  let : SecondCountableTopology (Mp m) := half_second_countable _
  let : SecondCountableTopology (Mp n) := half_second_countable _
  let : LocallyCompactSpace (Mp (m+n)) := half_locally_compact (symp_closed _)
  let : LocallyCompactSpace (mpSum m n).range := (merge_closed m n).locallyCompactSpace
  exact covering_of_finite _ ((merge_continuous m n).subtype_mk _)
    (mpSum m n).rangeRestrict_surjective (merge_finite m n)

end BMSZ.Counting.Metaplectic
