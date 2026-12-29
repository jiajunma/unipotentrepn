import CombUnipotent.AC.RelativeKernel
import CombUnipotent.AC.FilteredOperators

/-! # Finite Laurent sums and homogeneous representatives of a relation -/

noncomputable section
namespace BMSZ.AC.Relative
open Module Compact Graph
open scoped Classical

variable {I G k U V : Type} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
open Filtered
variable {F : Levels k U} {J : Levels k V}

variable (F) in
/-- The one-term section in the indicated degree. -/
def atom (i : ℤ) : F.piece i →ₗ[k] F.rees where
  toFun x := ⟨fun n ↦ if n = i then x.val else 0,by
    refine ⟨fun n ↦ ?_,(Set.finite_singleton i).subset ?_⟩
    · dsimp only
      split
      · subst n; exact x.property
      · exact Submodule.zero_mem _
    exact fun n h ↦ by by_contra hn; exact h (ite_eq_right hn)⟩
  map_add' x y := by
    apply Subtype.ext
    funext n
    simp [ite_add_ite]
  map_smul' r x := by
    apply Subtype.ext
    funext n
    simp [smul_ite]

theorem atom_apply (i n : ℤ) (x : F.piece i) :
    (atom F i x).val n = if n = i then x.val else 0 := rfl

theorem decompose (u : F.rees) :
    ∑ i ∈ u.prop.2.toFinset, atom F i ⟨u.val i,u.prop.1 i⟩ = u := by
  apply Subtype.ext
  funext j
  rw [Submodule.coe_sum,Finset.sum_apply]
  simp only [atom_apply,Finset.sum_ite_eq,Set.Finite.mem_toFinset,Function.mem_support]
  split
  · rfl
  · simp_all

@[elab_as_elim]
theorem induction {P : F.rees → Prop} (u : F.rees)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (term : ∀ i x, P (atom F i x)) : P u := by
  rw [← decompose u]
  exact Finset.sum_induction _ _ (fun _ _ h h' ↦ add _ _ h h') zero fun i _ ↦ term _ _

theorem atom_shift (i : ℤ) (x : F.piece i) (n : ℕ) :
    (F.shift ^ n) (atom F i x) =
      atom F (i+n) ⟨x.val,F.mono (by omega) x.property⟩ := by
  apply Subtype.ext
  funext j
  simp only [F.shift_pow,atom_apply,sub_eq_iff_eq_add]

theorem atom_lift {r : ℤ} (A : Operator F r) (i : ℤ) (x : F.piece i) :
    A.lift (atom F i x) = atom F (i+r) ⟨A.op x.val,A.raises i _ x.property⟩ := by
  apply Subtype.ext
  funext j
  change A.op ((atom F i x).val (j-r)) = _
  simp only [atom_apply,sub_eq_iff_eq_add,apply_ite A.op,map_zero]

variable (H : Submodule k F.rees) (hs : ∀ u ∈ H, F.shift u ∈ H)

include hs in
theorem raise_term {i j : ℤ} {x : U} (hx : x ∈ F.piece i)
    (h : atom F i ⟨x,hx⟩ ∈ H) (hi : i ≤ j) :
    atom F j ⟨x,F.mono hi hx⟩ ∈ H := by
  have hn (n : ℕ) : (F.shift ^ n) (atom F i ⟨x,hx⟩) ∈ H := by
    induction n with
    | zero => simpa using h
    | succ _ ih => rw [pow_succ',mul_apply_eq_comp]; exact hs _ ih
  have hm := hn (j-i).toNat
  rw [atom_shift] at hm
  have he : i + ((j-i).toNat : ℤ) = j := by omega
  convert hm using 1
  apply Subtype.ext
  funext l
  simp only [atom_apply,he]

/-- A coefficient is available as soon as one degree admits a witness.
Shift stability makes such coefficients a submodule. -/
def coefficients (hs : ∀ u ∈ H, F.shift u ∈ H) : Submodule k U where
  carrier := {x | ∃ (i : ℤ) (hx : x ∈ F.piece i), atom F i ⟨x,hx⟩ ∈ H}
  zero_mem' := ⟨0,Submodule.zero_mem _,by
    change atom F 0 0 ∈ H
    rw [map_zero]
    exact H.zero_mem⟩
  add_mem' := by
    rintro x y ⟨i,hx,hi⟩ ⟨j,hy,hj⟩
    let l := max i j
    let u : F.piece l := ⟨x,F.mono (le_max_left _ _) hx⟩
    let v : F.piece l := ⟨y,F.mono (le_max_right _ _) hy⟩
    refine ⟨l,(u+v).property,?_⟩
    change atom F l (u+v) ∈ H
    rw [map_add]
    exact H.add_mem (raise_term H hs hx hi (le_max_left _ _))
      (raise_term H hs hy hj (le_max_right _ _))
  smul_mem' := by
    rintro c x ⟨i,hx,hi⟩
    refine ⟨i,(F.piece i).smul_mem c hx,?_⟩
    change atom F i (c • (⟨x,hx⟩ : F.piece i)) ∈ H
    rw [map_smul]
    exact H.smul_mem _ hi

include hs in
theorem add_to_saturation (u : F.rees) (h : ∀ i, u.val i ∈ coefficients H hs) :
    u ∈ Rees.saturation F.shift H := by
  rw [← decompose u]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨j,hx,hj⟩ := h i
  rw [Rees.saturation_mem _ _ hs]
  refine ⟨(j-i).toNat,?_⟩
  rw [atom_shift]
  exact raise_term H hs hx hj (by omega)

end BMSZ.AC.Relative
