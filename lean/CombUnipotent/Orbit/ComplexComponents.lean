import CombUnipotent.Orbit.SpecialFlags

/-! # One or two orbits of complex isotropic subspaces, Counting Lemma 2.17 -/

noncomputable section

namespace BMSZ
open Module Orbit ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {k : ℕ} {P Q R : Submodule ℂ V}

theorem ClassicalSpace.Null.exists_iff (C : ClassicalSpace V) (k : ℕ) :
    (∃ P : Submodule ℂ V, C.Null P ∧ finrank ℂ P = k) ↔ 2*k ≤ finrank ℂ V := by
  constructor
  · rintro ⟨P,hp,rfl⟩; exact hp.dim_le
  intro hk
  rcases C.ε_cases with he|he
  · let D := ClassicalSpace.orthogonal k (finrank ℂ V-k)
    have hs : RowType D .D 0 := RowModel.type .D (k,finrank ℂ V-k)
    have hr : D.gradingSignature = (k,finrank ℂ V-k) := orthogonal_signature _ _
    obtain ⟨P,hp,h⟩ := (Isotropic.exists_iff (k := k) hs).mpr (by
      rw [hr]; exact ⟨le_rfl,by dsimp; omega,by intro h; contradiction⟩)
    obtain ⟨f,hf⟩ := complex_match (C := D) (D := C) he.symm (by
      rw [← D.gradingSignature_sum,hr]; dsimp; omega)
    exact ⟨_,Null.map (f := f) hp.null hf,(f.finrank_map_eq _).trans h⟩
  · have hn := skew_even C.nondegenerate (fun x y ↦ by rw [C.B_swap y x,he,neg_one_mul])
    let n := finrank ℂ V / 2
    let D := symplectic n
    have hs : RowType D .C 0 := RowModel.type .C (n,n)
    have hr : D.gradingSignature = (n,n) := symplectic_signature _
    obtain ⟨P,hp,h⟩ := (Isotropic.exists_iff (k := k) hs).mpr (by
      rw [hr]; exact ⟨by dsimp [n]; omega,by dsimp [n]; omega,by intro h; contradiction⟩)
    obtain ⟨f,hf⟩ := complex_match (C := D) (D := C) he.symm (by
      rw [← D.gradingSignature_sum,hr]; dsimp [n]; omega)
    exact ⟨_,Null.map (f := f) hp.null hf,(f.finrank_map_eq _).trans h⟩

namespace Orbit

/-- The only possible split is in positive even orthogonal dimension
with a half-dimensional isotropic space. -/
def SplitFlag (C : ClassicalSpace V) (k : ℕ) : Prop :=
  C.ε = 1 ∧ 0 < k ∧ 2*k = finrank ℂ V

theorem SpecialMove.single (hp : C.Null P) (hq : C.Null Q)
    (hk : finrank ℂ P = finrank ℂ Q) (hs : ¬SplitFlag C (finrank ℂ P)) :
    SpecialMove C C.isometryGroup P Q := by
  by_cases he : C.ε = 1
  · rw [SpecialMove.orthogonal he]
    rcases hp.dim_le.lt_or_eq with hn|hn
    · exact FlagMove.below_half hp hq he hk hn
    · have hz : finrank ℂ P = 0 := Nat.eq_zero_of_not_pos (fun h ↦ hs ⟨he,h,hn⟩)
      have hq' := hk.symm.trans hz
      rw [Submodule.finrank_eq_zero.mp hz,Submodule.finrank_eq_zero.mp hq']
      exact FlagMove.id _ _
  · obtain ⟨a,h⟩ := FlagMove.complex_exists hp hq hk
    exact ⟨a,h,fun ht ↦ (he ht).elim⟩

theorem SplitFlag.alternative (hp : C.Null P) (hs : SplitFlag C (finrank ℂ P)) :
    ∃ Q, C.Null Q ∧ FlagMove C.isometryGroup P Q (-1) := by
  obtain ⟨f,hf,hd,_⟩ := Null.opposite_det C ⊥ hs.1 (by
    rw [finrank_bot,← hs.2.2]; have := hs.2.1; omega)
  exact ⟨_,hp.map (f := f) hf,f,hf,hd,rfl⟩

theorem SplitFlag.two (hp : C.Null P) (hs : SplitFlag C (finrank ℂ P))
    (hq : FlagMove C.isometryGroup P Q (-1)) (hr : C.Null R)
    (hk : finrank ℂ P = finrank ℂ R) :
    SpecialMove C C.isometryGroup P R ↔ ¬ SpecialMove C C.isometryGroup Q R := by
  rw [SpecialMove.orthogonal hs.1,SpecialMove.orthogonal hs.1]
  constructor
  · intro h k
    have ht := h.unique (hq.trans k) hp hs.2.2
    norm_num at ht
  · intro h
    obtain ⟨a,ha⟩ := FlagMove.complex_exists hp hr hk
    rcases ha.signs (C := C) le_rfl with rfl|rfl
    · exact ha
    · exact (h (by simpa using (hq.symm (C := C) le_rfl).trans ha)).elim

end Orbit
end BMSZ
