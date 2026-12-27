import CombUnipotent.Cartans.RealParameterRootDifference

/-! # The stabilizer of every translated root lattice is the integral Weyl group -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit Symbols Cartans CartanSp Roots
variable {xs : DualPart} {s : Analysis.Kind} {G : Type} [Group G]
  {T : OrbitTable G} {D : G ≃* integralPair xs s} (E : Coordinates T D)

theorem rank_one {I : Type} [Fintype I] [Subsingleton I] (g : SignedPerm I)
    (h : parity g = 1) : g = 1 := by
  apply SignedPerm.ext
  · exact Equiv.ext fun _ ↦ Subsingleton.elim _ _
  · funext i
    rw [one_sign]
    rw [parity_apply,Fintype.prod_eq_single i (fun j hj ↦
      (hj (Subsingleton.elim j i)).elim)] at h
    exact h

include E in
theorem narrow (h : ¬ wide s (Indices xs s)) (v : T.ambient) : v = 1 := by
  unfold wide at h
  push Not at h
  let := h.2
  apply display_injective E
  rw [map_one]
  apply rank_one
  exact (allowed_iff _).mp ((E.range _).mp ⟨v,rfl⟩) h.1

theorem translated_iff (v : T.ambient) (ν : Indices xs s → ℤ) :
    (coset E).act v ν - ν ∈ rootSpan s _ ↔ v ∈ T.incl.range := by
  by_cases hw : wide s (Indices xs s)
  · rw [mem_iff hw, in_range_iff E]
    change (_ ∨ Even (total (act (goodHalf s) (E.read v) ν - ν))) ↔ _
    rw [even_iff]
    cases s <;> simp [goodHalf,obstruction]
  · rw [narrow E hw v, Coset.one, sub_self]
    exact iff_of_true (Submodule.zero_mem _) (Subgroup.one_mem _)

include E in
theorem translates (g : G) (ν : Indices xs s → ℤ) :
    (integral D).act g ν - ν ∈ rootSpan s _ := by
  rw [← integral_act E, translated_iff]
  exact ⟨g,rfl⟩

theorem full_stabilizer (v : T.ambient) (a : Indices xs s → ℤ) :
    (∀ μ, (coset E).act v μ - a ∈ rootSpan s _ ↔ μ - a ∈ rootSpan s _) ↔
      v ∈ T.incl.range := by
  constructor
  · intro h
    exact (translated_iff E v a).mp ((h a).mpr (by simp))
  · intro hv μ
    have hd := (translated_iff E v μ).mpr hv
    rw [← sub_add_sub_cancel ((coset E).act v μ) μ a]
    exact (rootSpan s _).add_mem_iff_right hd

end BMSZ.Counting.RealTorus.Coherent.Signed
