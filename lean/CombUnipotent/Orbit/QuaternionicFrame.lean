import CombUnipotent.Orbit.PairedOrder

/-! # Unitary J-pairs on a quaternionic isotropic subspace -/

noncomputable section

namespace BMSZ.Orbit.Orientation
open Module ClassicalSpace
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {k : ℕ} {x : Fin k → V}

structure Frame (C : ClassicalSpace V) (P : Submodule ℂ V) (x : Fin k → V) : Prop where
  mem : ∀ i, x i ∈ P
  orth : ∀ i j, C.h (x i) (x j) = if i = j then 1 else 0
  cross : ∀ i j, C.h (x i) (C.J (x j)) = 0

theorem axes_cartan (i : Fin k) :
    (quaternionicOrthogonal k).L (axes k i) = (quaternionicOrthogonal k).J (axes k i) := by
  change ((0 : Coord k),-(Pi.single i 1 : Coord k)) =
    (star (0 : Coord k),-star (Pi.single i 1 : Coord k))
  ext j <;> simp [Pi.single_apply]

theorem axes_frame (k : ℕ) : Frame (quaternionicOrthogonal k) ⊤ (axes k) := by
  let Y := quaternionicOrthogonal k
  refine ⟨fun _ ↦ trivial,fun i j ↦ ?_,fun i j ↦ ?_⟩
  · rw [ClassicalSpace.h,← axes_cartan,Y.B_L]
    exact (axes_paired k).orth i j
  · rw [ClassicalSpace.h,axes_cartan,Y.B_J,(axes_paired k).cross,map_zero]

theorem Frame.exists_of_dim [FiniteDimensional ℂ V] (hp : Isotropic C P) (he : C.ε = 1)
    (hd : C.d = -1) (hk : finrank ℂ P = 2*k) :
    ∃ x : Fin k → V, Frame C P x := by
  let Y := (quaternionicOrthogonal k).compactForm
  let A := (compact_adapted hp.real).space
  have hz : Y.gradingSignature = A.gradingSignature := by
    rw [Y.positive_signature rfl (fun _ ↦ rfl),A.positive_signature rfl (fun _ ↦ rfl),hk]
    simp [Coord,Module.finrank_prod,two_mul]
  have hh : Y.ε = A.ε := by
    change 1 * (-1 : ℂ) = C.ε * C.d
    rw [he,hd]
  obtain ⟨f,hf⟩ := (cartan_classification hh rfl).mpr hz
  refine ⟨fun i ↦ (f (axes k i)).val,⟨fun i ↦ (f (axes k i)).prop,fun i j ↦ ?_,fun i j ↦ ?_⟩⟩
  · exact (hf.metric _ _).trans ((axes_frame k).orth i j)
  · change A.h (f (axes k i)) (A.J (f (axes k j))) = 0
    rw [hf.real,hf.metric]
    exact (axes_frame k).cross i j

def left (C : ClassicalSpace V) (x : Fin k → V) (i : Fin k) (b : Bool) : V :=
  flag C x (.inl i,b)

theorem Frame.left_mem (h : Frame C P x) (hp : Isotropic C P) (i : Fin k) (b : Bool) :
    left C x i b ∈ P := by
  cases b
  · exact h.mem i
  · exact hp.real _ (h.mem i)

theorem Frame.left_metric (h : Frame C P x) (i j : Fin k) (b c : Bool) :
    C.h (left C x i b) (left C x j c) = if i = j ∧ b = c then 1 else 0 := by
  cases b <;> cases c
  · simp [left,flag,h.orth]
  · simp [left,flag,h.cross]
  · rw [← C.h_conj]; simp [left,flag,h.cross]
  · simp [left,flag,C.h_J,h.orth]

theorem flag_right (he : C.ε = 1) (hd : C.d = -1) (x : Fin k → V) (i : Fin k) (b : Bool) :
    flag C x (.inr i,b) = -C.L (C.J (left C x i (!b))) := by
  cases b <;> simp [left,flag,C.J_sq,he,hd]

theorem Frame.pair (h : Frame C P x) (he : C.ε = 1) (hd : C.d = -1)
    (i j : Fin k) (b c : Bool) : C.B (left C x i b) (flag C x (.inr j,c)) =
      if i = j ∧ b = !c then 1 else 0 := by
  rw [flag_right he hd,map_neg,← h.left_metric,ClassicalSpace.h,C.L_move,hd,neg_one_mul]

end BMSZ.Orbit.Orientation
