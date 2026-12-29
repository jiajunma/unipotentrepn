import CombUnipotent.Howe.SlotMotion
import CombUnipotent.Howe.FockSymbols

/-!
# Equivariant lower terms of a raising operator

Project the entire operator to each lower slot. The leading multiplier
has no component there. Commuting with the compact action before
projection gives equivariance separately in every degree.
-/

noncomputable section
namespace BMSZ.Howe
open Module MvPolynomial Analysis.SectionTen.Moment.Fock

variable {ι E M K : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup M] [Module ℂ M] {P : Split E} {β : (ι → ℂ) →ₗ[ℂ] E}
  {D : ℕ → Submodule ℂ M} {φ : Pol ι →ₗ[ℂ] M}

theorem component_commutes (a : End ℂ (Pol ι)) (ha : Degree a) (n : ℕ) (p : Pol ι) :
    (part n (a p)).val = a (part n p).val := by
  have he : (homogeneousComponent n).comp a = a.comp (homogeneousComponent n) := by
    refine homogeneous_ext fun d p ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, homogeneousComponent_of_mem (ha d p),
      homogeneousComponent_of_mem p.prop]
    split <;> simp
  exact DFunLike.congr_fun he p

theorem sum_parts {p : Pol ι} {d : ℕ} (hp : p.totalDegree ≤ d) :
    ∑ n ∈ Finset.range (d+1), (part n p).val = p := by
  refine Eq.trans (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) ?_).symm
    (decompose p)
  intro n _ hn
  rw [Finset.mem_range] at hn
  exact homogeneousComponent_eq_zero n p (by omega)

theorem subtract_top {p t : Pol ι} {d : ℕ} (ht : t ∈ Slot ι (d+2))
    (hp : (p-t).totalDegree ≤ d) :
    p = t + ∑ n ∈ Finset.range (d+1), (part n p).val := by
  rw [← sub_eq_iff_eq_add', ← sum_parts hp]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hz : part n t = 0 := Subtype.ext ((homogeneousComponent_of_mem ht).trans
    (ite_eq_right (by rw [Finset.mem_range] at hn; omega)))
  rw [map_sub, hz, sub_zero]

variable [Fintype ι] [Group K] [TopologicalSpace K] [TopologicalSpace M]
  [IsTopologicalAddGroup M] {H : ClassicalSpace E} {G : Set (End ℂ E)} {π : K →* (M →L[ℂ] M)}

namespace CompactMotion

variable (a : CompactMotion β φ G π) (c : Coordinates P β) (s : P.Symmetry H G)

theorem commute {A : End ℂ (Pol ι)} {U : End ℂ M}
    (hi : Function.Injective φ) (he : ∀ p, U (φ p) = φ (A p))
    (hk : ∀ k x, π k (U x) = U (π k x)) (k : K) (p : Pol ι) :
    a.r.op k (A p) = A (a.r.op k p) := by
  have h := hk k (φ p)
  rw [he, a.acts, a.acts, map_smul, he] at h
  exact hi (smul_right_injective _ (character_ne_zero a.χ k) h)

end CompactMotion

namespace Coordinates

variable (c : Coordinates P β)

def component (A : End ℂ (Pol ι)) (d n : ℕ) : P.Grade d →ₗ[ℂ] P.Grade n :=
  (c.slotEquiv n).toLinearMap.comp ((part n).comp
    (A.comp ((Slot ι d).subtype.comp (c.slotEquiv d).symm.toLinearMap)))

theorem component_slot (A : End ℂ (Pol ι)) (d n : ℕ) (p : Slot ι d) :
    c.component A d n (c.slotEquiv d p) = c.slotEquiv n (part n (A p.val)) := by
  change c.slotEquiv n (part n (A ((c.slotEquiv d).symm (c.slotEquiv d p)).val)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem component_intertwines (s : P.Symmetry H G) (a : CompactMotion β φ G π)
    {A : End ℂ (Pol ι)} (hk : ∀ k p, a.r.op k (A p) = A (a.r.op k p)) (d n : ℕ) :
    s.Intertwines (c.component A d n) := by
  intro g hg x
  obtain ⟨k, rfl⟩ := (show g ∈ Set.range a.κ from a.onto.ge hg)
  obtain ⟨p, rfl⟩ := (c.slotEquiv d).surjective x
  rw [a.on_slot c s, c.component_slot, c.component_slot, a.on_slot c s]
  apply congrArg (c.slotEquiv n)
  apply Subtype.ext
  change (part n (A (a.r.op k p.val))).val = a.r.op k (part n (A p.val)).val
  rw [← hk, component_commutes _ (a.r.degree k)]

end Coordinates
end BMSZ.Howe
