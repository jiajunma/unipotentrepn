import CombUnipotent.Orbit.NullComplement

/-! # The canonical subspace of an endomorphism from the two power filtrations

This construction does not use a Jordan basis. On a string of length
r it retains the floor of r/2 vectors at the kernel end.
-/

noncomputable section

namespace BMSZ.Orbit.HalfFlag
open Module LinearMap ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {U : Module.End ℂ W}

def piece (T : Module.End ℂ V) (i : ℕ) := ker (T^i) ⊓ range (T^i)

def stage (T : Module.End ℂ V) : ℕ → Submodule ℂ V
  | 0 => ⊥
  | n+1 => stage T n ⊔ piece T (n+1)

def space (T : Module.End ℂ V) : Submodule ℂ V := ⨆ i, piece T i

theorem ker_up (T : Module.End ℂ V) {i j : ℕ} (h : i ≤ j) : ker (T^i) ≤ ker (T^j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm,pow_add,Module.End.mul_eq_comp]
  exact ker_le_ker_comp _ _

theorem piece_le (T : Module.End ℂ V) (i : ℕ) : piece T i ≤ stage T i := by
  cases i with
  | zero => rw [piece,pow_zero]; exact inf_le_left.trans (le_of_eq (ker_id (R := ℂ) (M := V)))
  | succ i => exact le_sup_right

theorem stage_mono (T : Module.End ℂ V) : Monotone (stage T) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

theorem stage_ker (T : Module.End ℂ V) (i : ℕ) : stage T i ≤ ker (T^i) := by
  induction i with
  | zero => exact bot_le
  | succ i ih => exact sup_le (ih.trans (ker_up _ i.le_succ)) inf_le_left

theorem stage_le (T : Module.End ℂ V) (i : ℕ) : stage T i ≤ space T := by
  induction i with
  | zero => exact bot_le
  | succ i ih => exact sup_le ih (le_iSup (piece T) _)

theorem space_le {P : Submodule ℂ V} (h : ∀ i, piece T i ≤ P) : space T ≤ P := iSup_le h

theorem space_stages (T : Module.End ℂ V) : space T = ⨆ i, stage T i := by
  exact le_antisymm (space_le fun i ↦ (piece_le T i).trans (le_iSup _ i)) (iSup_le (stage_le T))

theorem space_eq {l : ℕ} (h : T^l = 0) : space T = stage T l := by
  refine le_antisymm (space_le fun i ↦ ?_) (stage_le T _)
  rcases le_total i l with hi|hi
  · exact (piece_le T i).trans (stage_mono T hi)
  · rw [piece,pow_eq_zero_of_le hi h,range_zero,inf_bot_eq]
    exact bot_le

theorem stage_previous (T : Module.End ℂ V) (i : ℕ) :
    stage T (i+1) ⊓ ker (T^i) = stage T i := by
  rw [stage,sup_inf_assoc_of_le _ (stage_ker T i),sup_eq_left]
  exact le_trans (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans
    (image_pow_le T i.le_succ)))) (piece_le T i)

theorem stage_inf (T : Module.End ℂ V) {i j : ℕ} (h : i ≤ j) :
    stage T j ⊓ ker (T^i) = stage T i := by
  induction j, h using Nat.le_induction with
  | base => exact inf_eq_left.mpr (stage_ker T i)
  | succ j hij ih =>
    have he : ker (T^j) ⊓ ker (T^i) = ker (T^i) := inf_eq_right.mpr (ker_up T hij)
    rw [← he,← inf_assoc,stage_previous,ih]

theorem space_inf (T : Module.End ℂ V) (i : ℕ) : space T ⊓ ker (T^i) = stage T i := by
  refine le_antisymm ?_ (le_inf (stage_le T i) (stage_ker T i))
  rintro x ⟨hx,hy⟩
  change x ∈ space T at hx
  rw [space_stages,Submodule.mem_iSup_of_directed _ (stage_mono T).directed_le] at hx
  obtain ⟨j,hj⟩ := hx
  rcases le_total i j with h|h
  · rw [← stage_inf T h]; exact ⟨hj,hy⟩
  · exact stage_mono T h hj

theorem intertwine_pow {f : V →ₗ[ℂ] W} (hf : ∀ x, U (f x) = f (T x))
    (i : ℕ) (x : V) : (U^i) (f x) = f ((T^i) x) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',pow_succ' T,Module.End.mul_eq_comp,Module.End.mul_eq_comp,
      comp_apply,comp_apply,ih,hf]

theorem functorial {f : V →ₗ[ℂ] W} (hf : ∀ x, U (f x) = f (T x)) :
    ∀ x ∈ space T, f x ∈ space U := by
  change space T ≤ (space U).comap f
  apply space_le
  rintro i x ⟨hx,hy⟩
  change f x ∈ space U
  apply le_iSup (piece U) i
  constructor
  · change (U^i) (f x) = 0
    rw [intertwine_pow hf,mem_ker.mp hx,map_zero]
  · obtain ⟨z,rfl⟩ := hy
    exact ⟨_,intertwine_pow hf i z⟩

theorem equivariant {f : V ≃ₗ[ℂ] W} (hf : ∀ x, U (f x) = f (T x)) :
    (space T).map f.toLinearMap = space U := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (functorial (f := f.toLinearMap) hf)) ?_
  have hg : ∀ y, T (f.symm y) = f.symm (U y) := by
    intro y; apply f.injective; rw [← hf,f.apply_symm_apply,f.apply_symm_apply]
  exact fun y hy ↦ ⟨_,functorial (f := f.symm.toLinearMap) hg y hy,f.apply_symm_apply y⟩

theorem invariant (T : Module.End ℂ V) : ∀ x ∈ space T, T x ∈ space T :=
  functorial (T := T) (U := T) (f := T) (fun _ ↦ rfl)

theorem null (h : T ∈ C.g) : C.Null (space T) := by
  have hh (i j : ℕ) (hij : i ≤ j) (x : V) (hx : x ∈ piece T i) (y : V) (hy : y ∈ piece T j) :
      C.B x y = 0 := by
    obtain ⟨z,rfl⟩ := image_pow_le T hij hy.2
    rw [C.B_swap,skew_pow h,mem_ker.mp hx.1,map_zero,mul_zero,mul_zero]
  have hs (i : ℕ) : space T ≤ C.B.orthogonal (piece T i) := by
    refine space_le fun j y hy x hx ↦ ?_
    rcases le_total i j with h|h
    · exact hh i j h x hx y hy
    · rw [C.B_swap,hh j i h y hy x hx,mul_zero]
  have ht : space T ≤ C.B.orthogonal (space T) := by
    refine space_le fun i x hx y hy ↦ ?_
    rw [C.B_swap,hs i hy _ hx,mul_zero]
  exact fun _ hx _ hy ↦ ht hy _ hx

end BMSZ.Orbit.HalfFlag
