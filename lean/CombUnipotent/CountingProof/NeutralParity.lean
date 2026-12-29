import CombUnipotent.CountingProof.StringSupport
import CombUnipotent.CountingProof.DualRows

/-! # The two parity summands in (6.12)

The weight spaces of the neutral operator have opposite parity
to the dimensions of the corresponding irreducible strings. This
identification is intrinsic and includes the zero representation.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open Module

open LinearMap BMSZ.Orbit Diagonal
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem rows_for_triple (A : Triple V) :
    ∃ xs : DualPart, ∃ hs : xs.SortedGE, (∀ d ∈ xs, 0 < d) ∧
      HasColumns A.E (diagram xs hs).transpose.colLens := by
  let D : DualGroup.Model (finrank ℂ V) .A V :=
    ⟨rfl, (by intro h; cases h), 0, fun _ ↦ rfl, (by intro h; cases h), (by intro h; cases h)⟩
  let X : DualGroup.lie D := ⟨A.E, by rw [DualGroup.lie_linear D rfl]; trivial⟩
  obtain ⟨xs, h⟩ := DualGroup.rows_exist (X := X) (raising_nilpotent A)
  exact ⟨xs, h.sorted, h.positive, h.columns⟩

theorem parity_complement (A : Triple V) (p : ℕ) (hb : p < 2) :
    IsCompl (paritySum A p) (paritySum A (1-p)) := by
  obtain ⟨xs, hs, hp, hc⟩ := rows_for_triple A
  obtain ⟨u, he, -, hf⟩ := triple_strings A hs hc
  exact parity_split (A := A) (u := u) ⟨he, hf⟩ hp p hb

/-- Every integral eigenvector belongs to the summand determined by its weight. -/
theorem eigen_mem_parity (A : Triple V) {x : V} {z : ℤ}
    (hx : A.H x = (z : ℂ) • x) (p : ℕ) (hp : p < 2)
    (hz : z % 2 = ((1-p : ℕ) : ℤ)) : x ∈ paritySum A p := by
  obtain ⟨xs, hs, hpos, hc⟩ := rows_for_triple A
  obtain ⟨u, he, hh, hf⟩ := triple_strings A hs hc
  apply (parity_mem_iff (A := A) (u := u) ⟨he, hf⟩ hpos p x).mpr
  intro j hj
  funext i
  have heq := congrFun (congrFun (hh x) j) i
  rw [hx, map_smul, Pi.smul_apply, Pi.smul_apply] at heq
  change (rowTriple (xs.get j)).H (u x j) i = (z : ℂ) • u x j i at heq
  rw [row_weight] at heq
  change u x j i = 0
  by_contra h
  have eq : (xs.get j : ℤ) - 1 - 2 * i.val = z := by
    exact_mod_cast smul_left_injective ℂ h heq
  omega

/-- The neutral weight convention is shifted by one from the row convention. -/
def weightSpan (A : Triple V) (p : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ z : ℤ, z % 2 = ((1-p : ℕ) : ℤ) ∧ A.H x = (z : ℂ) • x}

theorem weightSpan_le (A : Triple V) (p : ℕ) (hp : p < 2) : weightSpan A p ≤ paritySum A p := by
  apply Submodule.span_le.mpr
  rintro x ⟨z, hz, hx⟩
  exact eigen_mem_parity A hx p hp hz

theorem weightSpan_sup (A : Triple V) (p : ℕ) (hp : p < 2) :
    weightSpan A p ⊔ weightSpan A (1-p) = ⊤ := by
  obtain ⟨xs, hs, -, hc⟩ := rows_for_triple A
  obtain ⟨b, hb⟩ := neutral_basis A hs hc
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨c, rfl⟩
  by_cases hz : stringWeight c % 2 = ((1-p : ℕ) : ℤ)
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, hz, hb c⟩)
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨stringWeight c, by omega, hb c⟩)

theorem paritySum_eq (A : Triple V) (p : ℕ) (hp : p < 2) : paritySum A p = weightSpan A p := by
  have hl := weightSpan_le A p hp
  have hr := weightSpan_le A (1-p) (by omega)
  refine le_antisymm ?_ hl
  intro x hx
  have ht : x ∈ weightSpan A p ⊔ weightSpan A (1-p) := by rw [weightSpan_sup A p hp]; trivial
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp ht
  have hm : z ∈ paritySum A p := by simpa using (paritySum A p).sub_mem hx (hl hy)
  have he := (Submodule.disjoint_def.mp (parity_complement A p hp).disjoint) z hm (hr hz)
  simpa [he] using hy

end BMSZ.Counting.Neutral
