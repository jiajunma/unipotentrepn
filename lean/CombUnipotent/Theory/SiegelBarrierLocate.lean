import CombUnipotent.Theory.SiegelBarrierMetric

/-! # Detecting a strict step by a compact irreducible subspace -/

noncomputable section

namespace BMSZ.Theory.SiegelBarrier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelResidual
open GoodIntegral.OscillatorChoice.Rallis

variable {R : ClassicalGroup} {L : Sections R} {M N V W : Submodule ℂ L.X}

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} (B : ScalarSection u ψ L)

private theorem rank_bound {E D : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (f : E →ₗ⋆[ℂ] D) (hi : Function.Injective f) : finrank ℂ E ≤ finrank ℂ D := by
  let b := (Module.finBasis ℂ D).equivFun
  let g : E →ₗ[ℂ] (Fin (finrank ℂ D) → ℂ) :=
    { toFun := fun x i ↦ conj (b (f x) i)
      map_add' := by intro x y; ext1 i; simp only [map_add,Pi.add_apply]
      map_smul' := by
        intro c x
        ext1 i
        simp only [map_smulₛₗ,Pi.smul_apply,smul_eq_mul,map_mul,
          starRingEnd_apply,star_star,RingHom.id_apply] }
  have hg : Function.Injective g := by
    intro x y he
    apply hi
    apply b.injective
    exact funext fun i ↦ (starRingEnd ℂ).injective (congrFun he i)
  simpa using LinearMap.finrank_le_finrank_of_injective hg

include B in
/-- The complement of a proper invariant subspace inside a finite
compact submodule contains a nonzero irreducible summand. -/
theorem orthogonal (hs : Stable L V) (hf : FiniteDimensional ℂ V)
    (hM : Subrepresentation L.τ M) (hn : ¬ V ≤ M) :
    ∃ W ≤ V, Simple L W ∧ ¬ W ≤ M := by
  let S := V ⊓ M
  have hf' : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le
    (show S ≤ V from inf_le_left)
  let J : L.X →ₗ⋆[ℂ] Module.Dual ℂ S := S.dualRestrict.comp (pair B)
  let T := V ⊓ J.ker
  have ht : T ≠ ⊥ := by
    intro e
    have hi : Function.Injective (J.domRestrict V) := by
      rw [← LinearMap.ker_eq_bot]
      apply le_bot_iff.mp
      intro x hx
      have hz : x.val ∈ T := ⟨x.prop,hx⟩
      rw [e] at hz
      change x = 0
      exact Subtype.ext hz
    have hle := rank_bound (J.domRestrict V) hi
    rw [Subspace.dual_finrank_eq] at hle
    exact (Submodule.finrank_lt_finrank_of_lt (show S < V from
      lt_of_le_not_ge inf_le_left fun h ↦ hn (h.trans inf_le_right))).not_ge hle
  have ha : Stable L T := by
    intro a x hx
    refine ⟨hs a x hx.1,LinearMap.mem_ker.mpr ?_⟩
    ext y
    change pair B (L.τ a.val x) y.val = 0
    rw [adjoint]
    have hy : L.τ (a⁻¹).val y.val ∈ S :=
      ⟨hs _ _ y.prop.1,hM.2 _ _ y.prop.2⟩
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx.2) ⟨_,hy⟩
  have ht' : T ≤ V := inf_le_left
  obtain ⟨W,hw,hj⟩ := simple_in ha (Submodule.finiteDimensional_of_le ht') ht
  refine ⟨W,hw.trans ht',hj,fun he ↦ ?_⟩
  obtain ⟨x,hx,hx0⟩ := W.ne_bot_iff.mp hj.nonzero
  have hxs : x ∈ S := ⟨(hw hx).1,he hx⟩
  exact hx0 (definite B (LinearMap.congr_fun (LinearMap.mem_ker.mp (hw hx).2) ⟨x,hxs⟩))

include B in
theorem locate (h : u.frame.native.Natural ψ) (hM : Subrepresentation L.τ M)
    (hN : Subrepresentation L.τ N) (hlt : M < N) :
    ∃ W ≤ N, Simple L W ∧ ¬ W ≤ M := by
  obtain ⟨V,hv,hs,hf,hn⟩ := finite_in (.scalar B h (.inl rfl)) hM hN hlt
  obtain ⟨W,hw,hj,ha⟩ := orthogonal B hs hf hM hn
  exact ⟨W,hw.trans hv,hj,ha⟩

end BMSZ.Theory.SiegelBarrier
