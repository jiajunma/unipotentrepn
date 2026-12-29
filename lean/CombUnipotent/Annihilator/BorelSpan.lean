import CombUnipotent.Annihilator.NegativeIndependent
import CombUnipotent.Annihilator.SimpleLowering
import CombUnipotent.Annihilator.FlagBasis

/-! # Testing the Borel relations on the Cartan and positive root lines
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

open LieAlgebra LieModule
attribute [local instance] BMSZ.Counting.Continuation.AV.Flag.cartan

/-- A subspace of the Borel containing the Cartan and the positive
root vectors contains the whole Borel. -/
theorem borel_span (W : Submodule ℂ B.b)
    (hH : ∀ H : B.h, (⟨H.val, B.le H.prop⟩ : B.b) ∈ W)
    (he : ∀ (a : R.positive) (e : B.b), B.HasRoot a.val e.val → e ∈ W) :
    W = ⊤ := by
  let U := W.map B.b.incl.toLinearMap
  have hs : ⊤ ≤ U ⊔ Submodule.span ℂ (Set.range R.negative) := by
    rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' ℂ B.h D.L)]
    apply iSup_le
    intro χ x hx
    let α : B.Weight := χ.toLinear ℂ B.h D.L
    change x ∈ rootSpace B.h (⇑α) at hx
    by_cases ha : α = 0
    · rw [ha, show (⇑(0 : B.Weight) : B.h → ℂ) = 0 from rfl, rootSpace_zero_eq] at hx
      exact Submodule.mem_sup_left ⟨_, hH ⟨x,hx⟩, rfl⟩
    obtain ⟨y,hy,hy'⟩ := exists_forall_lie_eq_smul ℂ B.h D.L χ
    rcases B.positive_or_neg_of_hasRoot ha ⟨hy,hy'⟩ with hp | hp
    · let a : R.positive := ⟨α, (R.complete _).mpr hp⟩
      obtain ⟨e,f,he',hf,t⟩ := R.triple a
      obtain ⟨u,hu⟩ := generalized_line he' hf t (R.pair _ a.prop) hx
      rw [hu]
      exact Submodule.mem_sup_left (U.smul_mem _ ⟨_,
        he a ⟨e, R.root_vector_mem a he'⟩ he', rfl⟩)
    let a : R.positive := ⟨-α,(R.complete _).mpr hp⟩
    obtain ⟨v,hv⟩ := R.negative_line a (x := x)
      (by rw [show -a.val = α from neg_neg α]; exact hx)
    rw [hv]
    exact Submodule.mem_sup_right (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self a)))
  apply top_unique
  intro x _
  obtain ⟨_, ⟨y,hy,rfl⟩, z, hz, eq⟩ :=
    Submodule.mem_sup.mp (hs (Submodule.mem_top (x := x.val)))
  change y.val + z = x.val at eq
  have hz' : z ∈ B.b := by
    rw [show z = x.val - y.val from eq_sub_of_add_eq' eq]
    exact B.b.sub_mem x.prop y.prop
  obtain ⟨g,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hz
  have hg : g = 0 := funext fun a ↦ R.distinct_negative a _ g (Finset.mem_univ _) hz'
  rw [hg] at eq
  have hxy : y = x := Subtype.ext (by simpa using eq)
  exact hxy ▸ hy

end BMSZ.Counting.Continuation.AV.Flag.Roots
