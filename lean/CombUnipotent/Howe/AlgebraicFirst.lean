import CombUnipotent.Howe.AlgebraicLowest
import CombUnipotent.Howe.AlgebraicPropagation
import CombUnipotent.Howe.FirstCommutants

/-!
# The first surviving compact types in an algebraic quotient

Raise from each earlier grade. The image belongs to the subspace
already discarded. Reversing a finite compact intertwiner thus
rules out maps from the chosen complement to any earlier grade.
-/

noncomputable section
namespace BMSZ.Howe.Lowest
open Module AC.Orbits

variable {E M K : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [Group K] [AddCommGroup M] [Module ℂ M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  {P : Split E} {H : ClassicalSpace E} {G : Set (End ℂ E)} {s : P.Symmetry H G}
  {d : ℕ} {D : ℕ → Submodule ℂ M} {Y : ∀ n, P.Grade n ≃ₗ[ℂ] D n}
  {Z W : Submodule ℂ M} (J : Lowest (D d) Z)
  {π : K →* (M →L[ℂ] M)} {h : ∀ n, InvariantUnder π (D n)}
  {j : InvariantUnder π J.space}

theorem algebraic_first [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    (hc : Tested π) (j : InvariantUnder π J.space) (hd : ∀ n, FiniteDimensional ℂ (D n))
    (a : s.Models h Y) (b : s.Raises Y Z) (hg : QuadraticInvariants G)
    (he : ∀ n < d, D n ≤ Z) : J.First h j := by
  have := hd d
  have := Submodule.finiteDimensional_of_le J.inside
  intro n hn
  have := hd n
  apply reverse_vanishing hc j (h n)
  intro T ht
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact J.disjoint _ (T x).prop (a.raise_value b hg hn x
    (fun i hi F _ ↦ he i hi (F x).prop) _ ((J.incl_maps (h d) j).comp ht))

theorem algebraic_generate (hz : InvariantUnder π Z) (hf : J.First h j)
    (a : s.Models h Y) (b : s.Raises Y W) (hg : QuadraticInvariants G)
    (v : J.space)
    (hi : Z ≤ W) (hv : j.Generates v J.space W) (n : ℕ) :
    j.Generates v (D n) W := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T ht hm
    let F := T.codRestrict (D n) hm
    have he : j.Maps (h n) F := ht.restrict _ hm
    change (F v).val ∈ W
    rcases lt_trichotomy n d with hn | hn | hn
    · rw [hf n hn F he]
      exact W.zero_mem
    · subst n
      have hp := (J.proj_maps (h d) hz j).comp he
      have ha : (J.proj (F v)).val ∈ W := hv _ hp.coe (fun x ↦ (J.proj (F x)).prop)
      exact (sub_add_cancel (F v).val (J.proj (F v)).val) ▸ W.add_mem (hi (J.diff (F v))) ha
    have hp := he.comp (J.proj_maps (h d) hz j)
    have hx : ((F.comp J.proj) (J.incl v)).val ∈ W := by
      refine a.raise_value b hg hn (J.incl v) ?_ _ hp
      intro i hi U hu
      have hu' := hu.comp (J.incl_maps (h d) j)
      exact ih i hi _ hu'.coe (fun x ↦ (U (J.incl x)).prop)
    rwa [LinearMap.comp_apply, J.fixed] at hx

end BMSZ.Howe.Lowest
