import CombUnipotent.AC.TraceBlocks

/-! # Trace duality halves the tangent rank on the noncompact summand -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}


open LinearMap

variable [FiniteDimensional ℂ V]
  {U W : Submodule ℂ (Module.End ℂ V)} {x : Module.End ℂ V}

theorem paired_rank (h : tangent U x ≤ W) (hw : Perfect W)
    (f : U →ₗ[ℂ] Dual ℂ W) (hs : ∀ u w, f u w = mixed x U W u w ∨ f u w = -mixed x U W u w) :
    finrank ℂ f.range = rankAt U x := by
  let a := (ClassicalSpace.PolarOrbit.Infinitesimal.ad x).comp U.subtype
  have hk : f.ker = a.ker := by
    ext u
    rw [mem_ker,mem_ker]
    constructor
    · intro he
      apply hw _ (h ⟨u.val,u.prop,rfl⟩)
      intro w hw'
      rw [trace_mul_comm]
      have hz : f u ⟨w,hw'⟩ = 0 := by rw [he]; rfl
      rcases hs u ⟨w,hw'⟩ with ht|ht
      · exact ht.symm.trans hz
      exact neg_eq_zero.mp (ht.symm.trans hz)
    intro he
    apply LinearMap.ext
    intro w
    have hz : mixed x U W u w = 0 := by
      change trace ℂ V (a u * w.val) = 0
      rw [he,zero_mul,map_zero]
    rcases hs u w with ht|ht <;> simp [ht,hz]
  have hr : a.range = tangent U x := by
    unfold a
    rw [LinearMap.range_comp,Submodule.range_subtype]
    rfl
  have hh := f.finrank_range_add_finrank_ker
  rw [hk] at hh
  exact (Nat.add_right_cancel (hh.trans a.finrank_range_add_finrank_ker.symm)).trans
    (by rw [hr]; rfl)

theorem blocks (hx : x ∈ Q.p) : rankAt Q.p x = rankAt Q.k x := by
  let T := mixed x Q.k Q.p
  let F := T.dualMap.comp (Module.evalEquiv ℂ Q.p).toLinearMap
  have h₁ : finrank ℂ F.range = rankAt Q.p x :=
    paired_rank (noncompact_image hx) (compact_perfect Q) F
      (fun u w ↦ Or.inr (mixed_skew x w u))
  have h₂ : finrank ℂ T.range = rankAt Q.k x :=
    paired_rank (compact_image hx) (noncompact_perfect Q) T (fun _ _ ↦ Or.inl rfl)
  rw [← h₁,← h₂]
  unfold F
  rw [range_comp,range_eq_top.mpr (Module.evalEquiv ℂ Q.p).surjective,
    Submodule.map_top,finrank_range_dualMap_eq_finrank_range]

/-- Issue 210. The computation includes zero commutator images. -/
theorem half_rank (Q : ClassicalSpace V) : HalfRank Q := by
  intro x hx
  have hk := compact_image hx
  have hp := noncompact_image hx
  have he := blocks hx
  refine ⟨hk,hp,he,?_⟩
  have hs : tangent Q.k x ⊔ tangent Q.p x = tangent Q.g x := by
    unfold tangent
    rw [← Submodule.map_sup,Q.cartan_sup]
  have hd := Q.cartan_disjoint.symm.mono hk hp
  have hm := Submodule.finrank_sup_add_finrank_inf_eq (tangent Q.k x) (tangent Q.p x)
  rw [hs,hd.eq_bot,finrank_bot,add_zero] at hm
  exact hm.trans (by change rankAt Q.k x + rankAt Q.p x = _; rw [he,two_mul])

end BMSZ.AC.Boundary
