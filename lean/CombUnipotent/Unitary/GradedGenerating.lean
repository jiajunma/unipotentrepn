import CombUnipotent.Unitary.GradedStrings
import CombUnipotent.Unitary.HermitianHead

/-! # Identify the generating slots as actual graded Jordan heads -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

open Jordan
open StringSpace
variable {l : ℕ} (M : Fin l → RowModel) (C : ∀ i, Sides (M i).V)

theorem detect_head (i : Fin l) {x : (M i).V}
    (hx : String.bottom M i x ∈ Jordan.lower (String.X M) i.val) : x = 0 := by
  rw [← Isometry.primitive_rad (String.model M)] at hx
  apply String.regular
  intro y
  rw [← String.primitive_entry M i]
  exact hx.2 _ (String.killed M i y)

theorem injective_head (i : Fin l) : Function.Injective (String.bottom M i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact detect_head M i (by rw [hx]; exact Submodule.zero_mem _)

theorem string_head (i : Fin l) : Head (String.X M) i.val (range (String.bottom M i)) := by
  have hd : Disjoint (Jordan.lower (String.X M) i.val) (range (String.bottom M i)) := by
    apply Submodule.disjoint_def.mpr
    rintro _ hx ⟨x,rfl⟩
    rw [detect_head M i hx,map_zero]
  refine ⟨hd,Submodule.eq_of_le_of_finrank_eq (sup_le (lower_le _ _)
    (by rintro _ ⟨z,rfl⟩; exact String.killed M i z)) ?_⟩
  obtain ⟨P,hp⟩ := exists_head (String.X M) i.val
  have hs := Hermitian.dim_sup hp.disjoint
  rw [hp.cover] at hs
  have h := (String.model M).pair_size i.val
  rw [(String.exact_size M).2 i,(M i).space.gradingSignature_sum] at h
  rw [Hermitian.dim_sup hd,finrank_range_of_inj (injective_head M i),hs,
    Nat.add_right_cancel (h.trans hp.dim.symm)]

theorem string_part (i : Fin l) (b : Bool) :
    Part (grading M C) (String.X M) i.val b
      ((range ((C i).p b)).map (String.bottom M i)) := by
  constructor
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨String.killed _ _ _,⟨_,grading_head M C i b x⟩⟩
  · exact (string_head M i).disjoint.mono_right map_le_range
  · intro x hx
    have hk := hx.1
    rw [← (string_head M i).cover] at hk
    obtain ⟨y,hy,_,⟨z,rfl⟩,he⟩ := Submodule.mem_sup.mp hk
    rw [← (grading M C).fixed b hx.2,← he,map_add,grading_head]
    exact Submodule.mem_sup.mpr ⟨_,(grading_odd M C).lower hy b,_,⟨_,⟨z,rfl⟩,rfl⟩,rfl⟩

theorem read_slot (h : Label (grading M C) (String.X M) F) (i : Fin l) :
    F.value i.val = signature (C i) := by
  have hd (P : Submodule ℂ (M i).V) :
      finrank ℂ (P.map (String.bottom M i)) = finrank ℂ P := by
    have he := Parabolic.dim_image P (String.bottom M i)
    rwa [ker_eq_bot.mpr (injective_head M i),bot_inf_eq,finrank_bot,add_zero] at he
  rw [← multiplicities h (string_part M C i),signature,hd,hd]

end BMSZ.TypeA.Induction.Graded
