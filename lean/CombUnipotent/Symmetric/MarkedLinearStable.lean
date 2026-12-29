import CombUnipotent.Symmetric.MarkedLinearLie
import CombUnipotent.Symmetric.MarkedRealCentralizer
import CombUnipotent.Symmetric.MarkedTransport

/-! # Stability of a diagonal Lie algebra under the linear real structures -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Orbit
open scoped ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

variable {q : Bool} {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}

def unmarked (p : Fin n → Fin n) (hp : Function.Involutive p) : Marked n where
  partner := ⟨p, p, hp, hp⟩
  twice := hp
  plus _ := false
  single _ h := Bool.noConfusion h

variable (B : Basis (Fin n) ℂ V)

theorem common_line {v : V} (hv : v ≠ 0)
    (h : ∀ a ∈ diagonalLie B, ∃ c : ℂ, a v = c • v) :
    ∃ (i : Fin n) (t : ℂˣ), v = (t : ℂ) • B i := by
  have hn : ∃ i, B.repr v i ≠ 0 := by
    by_contra! ha
    apply hv
    apply B.repr.injective
    rw [map_zero]
    exact Finsupp.ext ha
  obtain ⟨i, hi⟩ := hn
  obtain ⟨c, hc⟩ := h _ (proj_mem B i)
  rw [proj_apply] at hc
  have hc0 : c ≠ 0 := by
    intro e
    rw [e, zero_smul] at hc
    exact smul_ne_zero hi (B.ne_zero i) hc
  refine ⟨i, Units.mk0 (c⁻¹ * B.repr v i) (mul_ne_zero (inv_ne_zero hc0) hi), ?_⟩
  change v = (c⁻¹ * B.repr v i) • B i
  rw [mul_smul, hc, inv_smul_smul₀ hc0]

variable (X : LinearData q V)

theorem j_line (hs : (linearConjugation X).Stable (diagonalLie B)) (i : Fin n) :
    ∃ (j : Fin n) (t : ℂˣ), X.J (B i) = (t : ℂ) • B j := by
  apply common_line B
  · exact fun e ↦ B.ne_zero i (X.square.injective (e.trans (map_zero X.J).symm))
  intro a ha
  obtain ⟨c, hc⟩ := (mem_diagonal B _).mp (hs a ha) i
  refine ⟨conj c, ?_⟩
  have he := jConj_apply X ((linearConjugation X).op a) (B i)
  change (linearConjugation X).op ((linearConjugation X).op a) (X.J (B i)) = _ at he
  rw [(linearConjugation X).sq, hc, map_smulₛₗ] at he
  exact he

theorem linear_adapted (hs : (linearConjugation X).Stable (diagonalLie B)) :
    ∃ x : Marked n, x.LinearFrame X B := by
  choose p t ht using j_line B X hs
  have hp : Function.Involutive p := by
    intro i
    have e := X.square (B i)
    rw [ht i, map_smulₛₗ, ht, smul_smul] at e
    exact Frame.label_eq B (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr (t i).ne_zero) (t (p i)).ne_zero) e
  exact ⟨unmarked p hp, fun i ↦ ⟨t i, ht i⟩⟩

theorem linear_stable {x : Marked n} (h : x.LinearFrame X B) :
    (linearConjugation X).Stable (diagonalLie B) := by
  intro a ha i
  obtain ⟨c, hc⟩ := (mem_diagonal B a).mp ha (x.partner i)
  obtain ⟨t, ht⟩ := h (x.partner i)
  rw [x.twice] at ht
  refine ⟨conj c, ?_⟩
  have he := jConj_apply X a (B (x.partner i))
  rw [hc, map_smulₛₗ, ht, map_smul, smul_comm (conj c)] at he
  exact smul_right_injective _ t.ne_zero he

theorem linear_stable_iff :
    (linearConjugation X).Stable (diagonalLie B) ↔ ∃ x : Marked n, x.LinearFrame X B :=
  ⟨linear_adapted B X, fun ⟨_, h⟩ ↦ linear_stable B X h⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
