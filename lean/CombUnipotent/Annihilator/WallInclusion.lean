import CombUnipotent.Annihilator.LayerPullSeries
import CombUnipotent.Annihilator.LayerPullHead
import CombUnipotent.Annihilator.WallSubrow
import CombUnipotent.Annihilator.WallRootStep

/-! # From genuine embeddings at positive integral roots to every surviving column
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem subrow_of_injection (ν μ : B.Weight) (hne : μ ≠ ν)
    (f : (Z.obj μ).V →ₗ[ℂ] (Z.obj ν).V) (hi : Function.Injective f)
    (hf : ∀ a v, f ((Z.obj μ).d a v) = (Z.obj ν).d a (f v)) :
    ∃ l : List I, (Z.factors ν).Perm (Z.label ν :: (l ++ Z.factors μ)) := by
  obtain ⟨t,ht⟩ := Composition.factors_of_injection f hf hi Y.simple Y.distinct
    (Z.series ν) (Z.series μ)
  have hm := ht.mem_iff.mpr (List.mem_append.mpr (Or.inr (Z.head_occurs μ)))
  apply Composition.subrow_pivot ht (Z.head_occurs ν)
  intro h
  exact hne (R.antisymm_total R.positive_cartan (Z.label_le R.lowered _ _ hm)
    (Z.label_le R.lowered _ _ h))

theorem column_of_embeddings (Q : R.Lattice)
    (he : ∀ (ν : B.Weight) (a : R.positive) (k : ℕ),
      ν (R.coroot a.val) = (k : ℂ) + 1 →
      ∃ f : (Z.obj (R.reflect a ν)).V →ₗ[ℂ] (Z.obj ν).V,
        Function.Injective f ∧ ∀ r v, f ((Z.obj (R.reflect a ν)).d r v) = (Z.obj ν).d r (f v)) :
    Z.WallColumn Q := by
  intro lam p q hr hdp hd v hv u
  refine Z.column_of_subrow Q lam p q hr hdp hd ?_ v hv u
  intro w hw
  obtain ⟨z,b,k,hz,hk,hb⟩ := R.wall_root_step Q lam p q hr hdp w hw
  refine ⟨z,hz,?_⟩
  rw [← hb]
  obtain ⟨f,hi,hf⟩ := he _ b k hk
  apply Z.subrow_of_injection _ _ _ f hi hf
  rw [R.reflect_apply, ne_eq, sub_eq_self, smul_eq_zero, or_iff_left ((R.complete _).mp b.prop).1,
    hk]
  exact_mod_cast Nat.succ_ne_zero k

end BMSZ.Counting.Continuation.AV.Standards
