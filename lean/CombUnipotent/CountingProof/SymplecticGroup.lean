import CombUnipotent.CountingProof.SymplecticSpace
import CombUnipotent.CountingProof.UnitaryAction
import CombUnipotent.CountingProof.HalfTopology

/-! # The real symplectic group in positive coordinates

The subgroup cut out by the real structure has the signed matrix
topology. Its action identifies it with the full real group on the
original alternating form. This gives the base of the double cover
even when the ambient space has dimension zero.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

open BMSZ.Counting.Standard BMSZ.TypeA.Induction

variable {n : ℕ}

def ordinary (n : ℕ) : group (balanced n) →* V (balanced n) ≃ₗ[ℂ] V (balanced n) :=
  (signatureSpace (balanced n)).group.subtype.comp (action _)

theorem ordinary_apply (g : group (balanced n)) (x : V (balanced n)) :
    ordinary n g x = projection _ g *ᵥ x := rfl

def symp (n : ℕ) : Subgroup (group (balanced n)) :=
  (symplecticSpace n).group.comap (ordinary n)

theorem mem_symp (g : group (balanced n)) :
    g ∈ symp n ↔ ∀ x, exchange n (projection _ g *ᵥ x) = projection _ g *ᵥ exchange n x := by
  constructor
  · intro hg
    change ordinary n g ∈ (symplecticSpace n).group at hg
    exact hg.1.2
  · intro h
    refine ⟨⟨?_, h⟩, fun e ↦ by cases e⟩
    intro v w
    change alternating n (projection _ g *ᵥ v) (projection _ g *ᵥ w) = alternating n v w
    rw [alternating_apply, alternating_apply, h, form_preserved]

theorem symp_closed (n : ℕ) : IsClosed (symp n : Set (group (balanced n))) := by
  change IsClosed {g | g ∈ symp n}
  simp only [mem_symp, Set.ofPred_forall]
  refine isClosed_iInter fun v ↦ isClosed_eq ?_ ?_
  · exact (exchange_cont n).comp ((projection_cont _).matrix_mulVec continuous_const)
  · exact (projection_cont _).matrix_mulVec continuous_const

theorem symplectic_group (n : ℕ) :
    (symplecticSpace n).group = (symplecticSpace n).space.realGroup := by
  ext g
  exact ⟨fun hg ↦ hg.1, fun hg ↦ ⟨hg, fun e ↦ by cases e⟩⟩

theorem symplectic_unitary {g : V (balanced n) ≃ₗ[ℂ] V (balanced n)}
    (hg : g ∈ (symplecticSpace n).group) : g ∈ (signatureSpace (balanced n)).group := by
  change Isometry.Preserves (signatureSpace _).form (signatureSpace _).form g
  rw [← symplectic_hermitian]
  exact ((symplecticSpace n).space.mem_realGroup.mp hg.1).2

def matrixAction (n : ℕ) : symp n →* (symplecticSpace n).group where
  toFun g := ⟨ordinary _ g.val, g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

theorem matrixAction_bijective (n : ℕ) : Function.Bijective (matrixAction n) := by
  constructor
  · intro g h e
    apply Subtype.ext
    apply (action_plain (g := balanced n) rfl).injective
    exact Subtype.ext (congrArg (fun x : (symplecticSpace n).group ↦ x.val) e)
  · rintro ⟨g, hg⟩
    obtain ⟨x, hx⟩ := action_onto (balanced n) ⟨g, symplectic_unitary hg⟩
    have e : ordinary n x = g := congrArg Subtype.val hx
    exact ⟨⟨x, show ordinary n x ∈ (symplecticSpace n).group by rwa [e]⟩, Subtype.ext e⟩

def sympEquiv (n : ℕ) : symp n ≃* (symplecticSpace n).group :=
  MulEquiv.ofBijective (matrixAction n) (matrixAction_bijective n)

theorem symp_apply (g : symp n) (x : V (balanced n)) :
    (sympEquiv n g).val x = projection _ g.val *ᵥ x := rfl

abbrev Mp (n : ℕ) := Half (symp n)

theorem symplectic_covering (n : ℕ) : IsCoveringMap (project (symp n)) :=
  projection_covering (symp_closed n)

theorem rank_zero (x : Mp 0) : x = 1 ∨ x = centralSign (symp 0) := by
  apply (projection_kernel x).mp
  apply Subtype.ext
  apply plain_injective rfl
  ext i
  exact isEmptyElim i

end BMSZ.Counting.Metaplectic
