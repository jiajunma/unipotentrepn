import CombUnipotent.Annihilator.VermaEnd
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Finite-dimensional subspaces for the adjoint action on the enveloping algebra -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module
open scoped Classical Pointwise

variable {D : LieData}

/-- A finite dimensional subspace stable under every commutator with a generator. -/
structure UnderAd (D : LieData) (M : Submodule ℂ D.U) : Prop where
  fg : M.FG
  stable : ∀ X : D.L, ∀ r ∈ M, D.gen X * r - r * D.gen X ∈ M

namespace UnderAd
variable {M N : Submodule ℂ D.U}

theorem scalar (D : LieData) (c : ℂ) :
    UnderAd D (Submodule.span ℂ {algebraMap ℂ D.U c}) := by
  refine ⟨Submodule.fg_span_singleton _,?_⟩
  intro X r hr
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hr
  rw [mul_smul_comm,smul_mul_assoc,Algebra.commutes c,sub_self]
  exact Submodule.zero_mem _

theorem generators (D : LieData) : UnderAd D (LinearMap.range D.gen) := by
  refine ⟨Module.Finite.iff_fg.mp inferInstance,?_⟩
  rintro X _ ⟨Y,rfl⟩
  exact ⟨_,D.bracket_gen X Y⟩

theorem sup (h : UnderAd D M) (k : UnderAd D N) : UnderAd D (M ⊔ N) := by
  refine ⟨h.fg.sup k.fg,?_⟩
  intro X r hr
  obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hr
  refine Submodule.mem_sup.mpr ⟨_,h.stable X s hs,_,k.stable X t ht,?_⟩
  rw [mul_add,add_mul]
  abel

theorem mul (h : UnderAd D M) (k : UnderAd D N) : UnderAd D (M * N) := by
  refine ⟨h.fg.mul k.fg,?_⟩
  intro X r hr
  refine Submodule.mul_induction_on hr ?_ ?_
  · intro s hs t ht
    have e : D.gen X * (s * t) - (s * t) * D.gen X =
        (D.gen X * s - s * D.gen X) * t + s * (D.gen X * t - t * D.gen X) := by
      simp only [mul_sub,sub_mul,mul_assoc]
      abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.mul_mem_mul (h.stable X s hs) ht)
      (Submodule.mul_mem_mul hs (k.stable X t ht))
  intro s t hs ht
  rw [mul_add,add_mul,add_sub_add_comm]
  exact Submodule.add_mem _ hs ht

theorem encloses (D : LieData) (r : D.U) : ∃ M, UnderAd D M ∧ r ∈ M := by
  have h : r ∈ Algebra.adjoin ℂ (Set.range D.gen) := by
    rw [show Algebra.adjoin ℂ (Set.range D.gen) = ⊤ from enveloping_generated D.L]
    trivial
  induction h using Algebra.adjoin_induction with
  | mem x hx => exact ⟨_,generators D,hx⟩
  | algebraMap c => exact ⟨_,scalar D c,Submodule.subset_span (Set.mem_singleton _)⟩
  | add x y _ _ ih jh =>
    obtain ⟨M,hm,hx⟩ := ih
    obtain ⟨N,hn,hy⟩ := jh
    exact ⟨_,hm.sup hn,Submodule.mem_sup.mpr ⟨_,hx,_,hy,rfl⟩⟩
  | mul x y _ _ ih jh =>
    obtain ⟨M,hm,hx⟩ := ih
    obtain ⟨N,hn,hy⟩ := jh
    exact ⟨_,hm.mul hn,Submodule.mul_mem_mul hx hy⟩

theorem finite_set (D : LieData) (s : Finset D.U) :
    ∃ M, UnderAd D M ∧ ∀ x ∈ s, x ∈ M := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,generators D,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨M,hm,hx⟩ := encloses D x
    obtain ⟨N,hn,hs⟩ := ih
    refine ⟨_,hm.sup hn,fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp hy with rfl|ht
    · exact Submodule.mem_sup_left hx
    · exact Submodule.mem_sup_right (hs y ht)

end UnderAd

end BMSZ.Counting.Continuation.AV
