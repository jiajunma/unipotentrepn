import CombUnipotent.Theory.JAMSDuflo
import CombUnipotent.Theory.PrimitiveKernel

/-! # From the full center to the annihilator test in JAMS (2.2) -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family

variable {f : Family} {n : ℕ} {l : List ℤ}

/-- The full-center comparison is a separate hypothesis. In particular,
the even orthogonal kernel only tests the invariant part of the center. -/
theorem greatest_over (χ : TypeAPacket.Character (f.U n))
    (hk : f.kernel n l = {u | ∃ z : Subalgebra.center ℂ (f.U n), z.val = u ∧ χ z = 0}) :
    IsGreatest {I | Over l I} (TypeAPacket.maximal (duflo f n) χ) := by
  let M := TypeAPacket.maximal (duflo f n) χ
  have hm := TypeAPacket.maximal_spec (duflo f n) χ
  have hle : ∀ I : TwoSidedIdeal (f.U n), I ≠ ⊤ → f.kernel n l ⊆ I → I ≤ M := by
    intro I hi hI
    apply le_maximal χ hi
    intro z hz
    exact hI (by rw [hk]; exact ⟨z, rfl, hz⟩)
  have hsub : f.kernel n l ⊆ M := by
    rw [hk]
    rintro _ ⟨z, rfl, hz⟩
    exact hm.2 z hz
  refine ⟨⟨hm.1.1, hsub, ?_⟩, fun I hI ↦ hle I hI.1 hI.2.1⟩
  intro a ha x hx
  have hp : M.comap a.symm ≠ ⊤ := by
    intro ht
    have h1 : a.symm 1 ∈ M :=
      (TwoSidedIdeal.mem_comap a.symm).mp ((M.comap a.symm).one_mem_iff.mpr ht)
    rw [map_one] at h1
    exact hm.1.1 (M.one_mem_iff.mp h1)
  have hs : f.kernel n l ⊆ M.comap a.symm := by
    intro z hz
    apply (TwoSidedIdeal.mem_comap a.symm).mpr
    rw [a.symm_apply_eq.mpr (hz.2.1 a ha).symm]
    exact hsub hz
  apply hle _ hp hs
  apply (TwoSidedIdeal.mem_comap a.symm).mpr
  rwa [a.symm_apply_apply]

/-- With the full central kernel identified, the existential maximal
stable ideal in (2.2) is precisely the two-sided kernel of the action. -/
theorem killed_iff (χ : TypeAPacket.Character (f.U n))
    (hk : f.kernel n l = {u | ∃ z : Subalgebra.center ℂ (f.U n), z.val = u ∧ χ z = 0})
    {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (d : f.U n →ₐ[ℂ] Module.End ℂ V) :
    Killed l d ↔ Annihilator.ideal d = TypeAPacket.maximal (duflo f n) χ := by
  have hg := greatest_over χ hk
  rw [← Annihilator.maximal (d := d) (TypeAPacket.maximal_spec (duflo f n) χ).1]
  constructor
  · rintro ⟨I, hi, h⟩ x hx
    exact Annihilator.mem.mpr (h x (hi.2 hg.1 (hg.2 hi.1) hx))
  · intro h
    exact ⟨_, ⟨hg.1, fun _ hi _ ↦ hg.2 hi⟩, fun x hx ↦ Annihilator.mem.mp (h hx)⟩

end BMSZ.Theory.Paper.JAMS.Family
