import CombUnipotent.Analysis.IntegralCycleSpace

/-! # Additivity of every joint sign multiplicity -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap
open scoped Classical

universe u
variable {I : Type*} {L M N : Type u}
  [AddCommGroup L] [Module ℂ L] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {v : I → L → L} {w : I → M → M} {t : I → N → N}
  {A : Finset I} {ε : I → Bool} {i : I} {x : M}

theorem System.image (hw : System w) (ht : System t)
    (q : M →ₗ[ℂ] N) (ho : Function.Surjective q)
    (hq : ∀ i x, q (w i x) = t i (q x)) (A : Finset I) (ε : I → Bool) :
    (space w A ε).map q = space t A ε := by
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    apply ht.mem.mpr
    intro i hi
    rw [← hq,hw.mem.mp hy i hi,map_smul]
  induction A using Finset.induction_on with
  | empty =>
    intro y _
    obtain ⟨x,rfl⟩ := ho y
    exact ⟨x,hw.mem.mpr (by simp),rfl⟩
  | @insert i A hi ih =>
    intro y hy
    have hA : y ∈ space t A ε := ht.mem.mpr
      (fun j hj ↦ ht.mem.mp hy j (Finset.mem_insert_of_mem hj))
    obtain ⟨z,hz,rfl⟩ := ih hA
    refine ⟨_,hw.extend hz i,?_⟩
    rw [map_smul,map_add,map_smul,hq,ht.mem.mp hy _ (Finset.mem_insert_self _ _),
      smul_smul,bit_square,one_smul,← two_smul ℂ,smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),
      one_smul]

theorem System.pre (hv : System v) (hw : System w)
    (j : L →ₗ[ℂ] M) (hi : Function.Injective j)
    (hj : ∀ i x, j (v i x) = w i (j x)) (A : Finset I) (ε : I → Bool) :
    (space w A ε).comap j = space v A ε := by
  ext x
  rw [Submodule.mem_comap,hv.mem,hw.mem]
  exact ⟨fun h i hi' ↦ hi (by rw [hj,h _ hi',map_smul]),
    fun h i hi' ↦ by rw [← hj,h _ hi',map_smul]⟩

variable {v' : I → L →+ L} {w' : I → M →+ M} {t' : I → N →+ N}
  (e : Seq (S := ℂ) v' w' t')

include e in
theorem Seq.rank [FiniteDimensional ℂ M] :
    finrank ℂ M = finrank ℂ L + finrank ℂ N := by
  have h := finrank_range_add_finrank_ker e.q
  rw [range_eq_top.mpr e.onto,finrank_top,← e.exact,finrank_range_of_inj e.inj,add_comm] at h
  exact h.symm

include e in
theorem Seq.multiplicity [FiniteDimensional ℂ M]
    (hv : System (fun i ↦ v' i)) (hw : System (fun i ↦ w' i)) (ht : System (fun i ↦ t' i))
    (A : Finset I) (ε : I → Bool) :
    finrank ℂ (space (fun i ↦ w' i) A ε) = finrank ℂ (space (fun i ↦ v' i) A ε) +
      finrank ℂ (space (fun i ↦ t' i) A ε) := by
  have hq := hw.image ht e.q e.onto e.right A ε
  have hs := (e.inside (fun i _ h ↦ hw.stable h i) (fun i _ h ↦ ht.stable h i) hq).rank
  rw [hv.pre hw e.j e.inj e.left] at hs
  exact hs

end BMSZ.Analysis.SectionTen.Moment.Cycle
