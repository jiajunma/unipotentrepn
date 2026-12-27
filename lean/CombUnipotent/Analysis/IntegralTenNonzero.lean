import CombUnipotent.Analysis.IntegralGoodWeak
import CombUnipotent.Analysis.IntegralTenAssociated

/-! # Support on an open orbit gives a nonzero associated cycle -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u

open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {E : Type*} [AddCommGroup E] [Module (Poly V) E] [Module ℂ E]
  [IsScalarTower ℂ (Poly V) E] [Module.Finite (Poly V) E]
  {x : Module.End ℂ V} {I : Ideal (Poly V)}

theorem Moment.fibre_pos (hs : point x ∈ Module.support (Poly V) E) :
    0 < finrank ℂ (Fibre E x) := by
  have hp : point x ∈ Module.support (Poly V) (Fibre E x) := by
    change point x ∈ Module.support (Poly V)
      (E ⧸ ((point x).asIdeal • ⊤ : Submodule (Poly V) E))
    rw [Module.support_quotient]
    exact ⟨hs,fun _ h ↦ h⟩
  have : Nontrivial (Fibre E x) := by
    by_contra! h
    rw [Module.support_eq_empty] at hp
    exact hp
  have := finite_fibre E x
  exact Module.finrank_pos

theorem Moment.first_fibre (h : I ≤ (point x).asIdeal)
    (hs : point x ∈ Module.support (Poly V) E) :
    0 < finrank ℂ (Fibre (Moment.Layer E I 0) x) := by
  rw [fibre_rank E h,power_zero]
  let e : (⊤ : Submodule (Poly V) E) ≃ₗ[Poly V] E := Submodule.topEquiv
  have : Module.Finite (Poly V) (⊤ : Submodule (Poly V) E) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  exact fibre_pos (Module.support_subset_of_surjective e.toLinearMap e.surjective hs)

variable {xs : DualPart} {O : OrbitRanks V xs} {v : SYD.Cycle}

theorem OrbitRanks.positive (h : O.reads E v) {j : SYD.Point} (hj : j ∈ O.points)
    (hs : point (O.matrix j) ∈ Module.support (Poly V) E) : 0 < v j := by
  obtain ⟨n,hn,hf,rfl⟩ := h
  have hp := first_fibre (O.vanish j hj) hs
  have hn' : 0 < n := by
    by_contra! hz
    have he : (⊤ : Submodule (Poly V) E) = ⊥ := by
      simpa only [Nat.eq_zero_of_le_zero hz,power_zero] using hn
    have : Subsingleton E := ⟨fun x y ↦ sub_eq_zero.mp (show x-y ∈ (⊥ : Submodule (Poly V) E)
      from he ▸ Submodule.mem_top)⟩
    rw [Module.support_eq_empty] at hs
    exact hs
  rw [weak,sum_apply,Finset.sum_eq_single_of_mem j hj]
  · rw [Finsupp.single_eq_same]
    exact_mod_cast Finset.sum_pos' (s := Finset.range n)
      (f := fun k ↦ finrank ℂ (Fibre (Moment.Layer E O.ideal k) (O.matrix j)))
      (fun _ _ ↦ Nat.zero_le _) ⟨0,Finset.mem_range.mpr hn',hp⟩
  · intro y _ hy
    exact Finsupp.single_eq_of_ne hy.symm

theorem OrbitRanks.nonzero (h : O.reads E v) {j : SYD.Point} (hj : j ∈ O.points)
    (hs : point (O.matrix j) ∈ Module.support (Poly V) E) : v ≠ 0 := by
  intro hz
  have he := O.positive h hj hs
  simp [hz] at he

end BMSZ.Analysis.SectionTen
