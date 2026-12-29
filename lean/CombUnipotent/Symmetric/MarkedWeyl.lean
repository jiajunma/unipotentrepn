import CombUnipotent.Symmetric.MarkedRoots

/-! # The stabilizer of the compact subspace before marking single letters -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv
open scoped Classical

variable {n : ℕ} (x y : Marked n) (u : Bool) (g : S n)

/-- Forget the components or the signature, retaining the Cartan involution. -/
def bare : Marked n where
  partner := x.partner
  twice := x.twice
  plus _ := false
  single _ h := by contradiction

theorem mem_bare : g ∈ x.bare.stab ↔ ∀ i, x.partner (g i) = g (x.partner i) :=
  (x.bare.mem_stab g).trans ⟨And.left, fun h ↦ ⟨h, fun _ ↦ rfl⟩⟩

theorem stab_le : x.stab ≤ x.bare.stab :=
  fun k hk ↦ (x.mem_bare k).mpr ((x.mem_stab k).mp hk).1

theorem axis_pull (i : Fin n) : axis (g i) ∘ g = axis i := by
  funext k
  simp [axis]

theorem coroot_pull (i j : Fin n) : coroot (g i) (g j) ∘ g = coroot i j := by
  funext k
  simp [coroot, axis]

theorem pair_sum_mem (i : Fin n) : axis i + axis (x.partner i) ∈ x.compactPart true := by
  rw [mem_compactPart]
  intro k
  simp [x.axis_partner, x.twice i, add_comm]

theorem linear_transport (h : ∀ v, v ∘ g ∈ x.compactPart false ↔ v ∈ y.compactPart false)
    (i : Fin n) : y.partner (g i) = g (x.partner i) := by
  have hroot (j : Fin n) : y.imaginary false (g i) (g j) ↔ x.imaginary false i j := by
    unfold imaginary
    rw [← h, coroot_pull, Ne, g.injective.eq_iff]
  by_cases hi : x.partner i = i
  · rw [hi]
    by_contra hn
    obtain ⟨j, hj⟩ := g.surjective (y.partner (g i))
    have hw := (y.linear_iff (g i) (g j)).mpr ⟨by rw [hj]; exact Ne.symm hn, hj.symm⟩
    obtain ⟨he, hj'⟩ := (x.linear_iff i j).mp ((hroot j).mp hw)
    exact he (hi.symm.trans hj')
  · exact ((y.linear_iff _ _).mp ((hroot _).mpr
      ((x.linear_iff _ _).mpr ⟨Ne.symm hi, rfl⟩))).2

theorem unitary_transport (h : ∀ v, v ∘ g ∈ x.compactPart true ↔ v ∈ y.compactPart true)
    (i : Fin n) : y.partner (g i) = g (x.partner i) := by
  have hf : y.partner (g i) = g i ↔ x.partner i = i := by
    rw [← y.axis_mem, ← x.axis_mem, ← h, axis_pull]
  by_cases hi : x.partner i = i
  · rw [hi, hf]
    exact hi
  have hv : axis (g i) + axis (g (x.partner i)) ∈ y.compactPart true := by
    rw [← h]
    change (axis (g i) ∘ g) + (axis (g (x.partner i)) ∘ g) ∈ _
    rw [axis_pull, axis_pull]
    exact x.pair_sum_mem i
  rw [mem_compactPart] at hv
  by_contra hn
  have hn' := hf.not.mpr hi
  simpa [axis, hn, hn', Ne.symm hi, g.injective.eq_iff] using hv (g i)

/-- A change of numbering carries the compact Cartan exactly when it
intertwines the involutions. This includes zero and one fixed letter. -/
theorem compact_transport_iff :
    (∀ v, v ∘ g ∈ x.compactPart u ↔ v ∈ y.compactPart u) ↔
      ∀ i, y.partner (g i) = g (x.partner i) := by
  constructor
  · cases u
    · exact x.linear_transport y g
    · exact x.unitary_transport y g
  · intro hp v
    rw [mem_compactPart, mem_compactPart]
    simp only [Function.comp_apply, ← hp]
    refine ⟨fun h k ↦ ?_, fun h k ↦ h (g k)⟩
    obtain ⟨j, rfl⟩ := g.surjective k
    exact h j

theorem compact_stabilizer :
    (∀ v, v ∘ g ∈ x.compactPart u ↔ v ∈ x.compactPart u) ↔ g ∈ x.bare.stab :=
  (x.compact_transport_iff x u g).trans (x.mem_bare g).symm

theorem sign_restrict (k : x.stab) :
    x.bare.imSign u (Subgroup.inclusion x.stab_le k) = x.imSign u k := rfl

end BMSZ.Counting.Symmetric.Marked
