import CombUnipotent.Orbit.ComplexPartition
import CombUnipotent.Orbit.CompactReal
import CombUnipotent.Orbit.JordanSimilarity
import CombUnipotent.Orbit.Mixed

/-! # Existence of all admissible complex matrix orbits -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace SYD Analysis Jordan DualPart

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}
  {s : Kind} {xs : DualPart} {o : Bool} {γ : RootType}

/-- Choose signs on any classical partition using an auxiliary
non-quaternionic real form. -/
theorem Partition.signed (hp : Partition (orthogonal s) xs) (hq : quaternionic s = false) :
    ∃ E, Typed s E ∧ cols E = xs := by
  induction xs generalizing s with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons a xs ih =>
    obtain ⟨hk,hs⟩ := sorted_cons.mp hp.sorted
    obtain ⟨ht,hb⟩ := (parity_cons _ _ _).mp hp.parity
    obtain ⟨E,he,rfl⟩ := ih (s := s.dual)
      ⟨hs,by rwa [orthogonal_dual]⟩ (by rwa [quaternionic_dual])
    rw [first_cols] at hk hb
    have hv : ∃ z : Signs, RowOK s z ∧ z.1 + z.2 + rows E = a := by
      by_cases ho : oddFree s
      · exact ⟨(a-rows E,0),by simp [RowOK,ho,hq],by dsimp; omega⟩
      · have h := hb (by cases s <;> simp_all [oddFree,orthogonal,quaternionic])
        exact ⟨((a-rows E)/2,(a-rows E)/2),by simp [RowOK,ho],by dsimp; omega⟩
    obtain ⟨z,hz,hr⟩ := hv
    exact ⟨z::E,⟨hz,he⟩,by rw [cols,rows,hr]⟩

theorem skew_transport {T : Module.End ℂ V} (ht : T ∈ C.g)
    {f : V ≃ₗ[ℂ] W} (hf : ∀ x y, D.B (f x) (f y) = C.B x y) : f.conj T ∈ D.g := by
  intro x y
  obtain ⟨x,rfl⟩ := f.surjective x
  obtain ⟨y,rfl⟩ := f.surjective y
  change D.B (f (T (f.symm (f x)))) (f y) + D.B (f x) (f (T (f.symm (f y)))) = 0
  rw [f.symm_apply_apply,f.symm_apply_apply,hf,hf]
  exact ht x y

theorem HasColumns.conj [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {T : Module.End ℂ V} (hc : HasColumns T xs) (f : V ≃ₗ[ℂ] W) :
    HasColumns (f.conj T) xs := by
  apply (similar_iff hc).mp
  refine ⟨f,fun x ↦ ?_⟩
  change f (T (f.symm (f x))) = _
  rw [f.symm_apply_apply]

variable [FiniteDimensional ℂ V]

theorem Partition.matrix (hp : Partition o xs) (he : C.ε = if o then 1 else -1)
    (hd : xs.sum = finrank ℂ V) : ∃ T ∈ C.g, HasColumns T xs := by
  let s : Kind := if o then .D else .C
  have ho : orthogonal s = o := by cases o <;> rfl
  obtain ⟨E,ht,rfl⟩ := (show Partition (orthogonal s) xs by rwa [ho]).signed
    (by cases o <;> rfl)
  let A := RowModel.model s (sig E)
  have hs : RowType A.space s 0 := RowModel.type _ _
  have hz : A.space.gradingSignature = sig E := RowModel.signature ht.signature
  obtain ⟨X,hx,hc,_⟩ := ht.matrix hs hz.symm
  obtain ⟨f,hf⟩ := complex_match (C := A.space) (D := C) (by rw [hs.sign,ho,he])
    (hc.size.symm.trans hd)
  exact ⟨_,skew_transport hx.skew hf,hc.conj f⟩

theorem complex_exists_iff (he : C.ε = if o then 1 else -1) (xs : DualPart) :
    (∃ T ∈ C.g, HasColumns T xs) ↔ Partition o xs ∧ xs.sum = finrank ℂ V :=
  ⟨fun ⟨_,h,hc⟩ ↦ ⟨hc.partition h he,hc.size⟩,fun ⟨hp,hd⟩ ↦ hp.matrix he hd⟩

/-- Existence on the given bilinear space for the output of (2.11),
also when the good part vanishes or the displayed columns have zeroes. -/
theorem DualOrbit.matrix (h : DualOrbit xs γ)
    (he : C.ε = if orthogonal (ordinary γ) then 1 else -1)
    (hd : orbitDim xs γ = finrank ℂ V) : ∃ T ∈ C.g, HasColumns T (bvFull xs γ) := by
  have hp : Partition (orthogonal (ordinary γ)) (bvFull xs γ) :=
    collapse_partition (bvRaw_sorted h.sorted _ _) _
  apply hp.matrix he
  have hh := h.bv_card
  rw [card_diagram] at hh
  exact hh.trans hd

end BMSZ.Orbit
