import CombUnipotent.Analysis.PositiveRealTensor

/-!
# Density of the actual finite oscillator sums

The same second-factor vectors must be dense in the smooth model and
satisfy the finite-vector condition in the Hilbert model. Hilbert-space
density alone is not used to infer smooth density.
-/

noncomputable section
namespace BMSZ.Analysis.Positive

variable {X Y Z : Type*} {E F U : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup U] [Module ℂ U]

/-- Finite sums with the same indexing convention as the Gram integral. -/
def finiteSums (t : X → Y → E) : AddSubmonoid E where
  carrier := {z : E | ∃ (n : ℕ) (x : Fin n → X) (y : Fin n → Y), z = ∑ i, t (x i) (y i)}
  zero_mem' := ⟨0,Fin.elim0,Fin.elim0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨m,x,y,rfl⟩ ⟨n,u,v,rfl⟩
    refine ⟨m+n,Fin.append x u,Fin.append y v,?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]

omit [Module ℂ E] in
theorem mem_finiteSums (t : X → Y → E) (x : X) (y : Y) : t x y ∈ finiteSums t :=
  ⟨1,fun _ ↦ x,fun _ ↦ y,by simp⟩

variable [TopologicalSpace E] [IsTopologicalAddGroup E]
  [TopologicalSpace F] [IsTopologicalAddGroup F]
  [TopologicalSpace U] [IsTopologicalAddGroup U]

/-- Apply the smooth splitting to two dense sets of smooth vectors. -/
theorem dense_tensor_image (a : X → E) (b : Y → F)
    (ha : DenseRange a) (hb : DenseRange b)
    (T : CompletedTensor E F →L[ℂ] U) (hT : DenseRange T) :
    Dense (finiteSums (fun x y ↦ T (pureTensor (a x) (b y))) : Set U) := by
  let t := fun x y ↦ T (pureTensor (a x) (b y))
  let D := (finiteSums t).topologicalClosure
  have hc : IsClosed (D : Set U) := (finiteSums t).isClosed_topologicalClosure
  intro z
  refine hT.induction_on (p := fun w ↦ w ∈ D) z hc ?_
  intro w
  refine CompletedTensor.induct (P := fun w ↦ T w ∈ D) w (hc.preimage T.continuous) ?_ ?_
  · intro e f
    refine (ha.prodMap hb).induction_on (p := fun q ↦ T (pureTensor q.1 q.2) ∈ D) (e,f)
      (hc.preimage (T.continuous.comp continuous_pureTensor)) ?_
    exact fun q ↦ (finiteSums t).le_topologicalClosure (mem_finiteSums t q.1 q.2)
  · intro x y hx hy
    rw [map_add]
    exact D.add_mem hx hy

/-- Tensor the input representation with the split oscillator. -/
theorem dense_nested (a : X → E) (ha : DenseRange a) (b : Z → Y → F)
    (hb : Dense (finiteSums b : Set F)) :
    Dense (finiteSums (fun x : X × Z ↦ fun y ↦ pureTensor (a x.1) (b x.2 y)) :
      Set (CompletedTensor E F)) := by
  let t := fun x : X × Z ↦ fun y ↦ pureTensor (a x.1) (b x.2 y)
  let D := (finiteSums t).topologicalClosure
  have hc : IsClosed (D : Set (CompletedTensor E F)) :=
    (finiteSums t).isClosed_topologicalClosure
  intro w
  refine CompletedTensor.induct (P := fun v ↦ v ∈ D) w hc ?_ (fun _ _ ↦ D.add_mem)
  intro e f
  refine ha.induction_on (p := fun e ↦ pureTensor e f ∈ D) e
    (hc.preimage (continuous_pureTensor.comp (continuous_id.prodMk continuous_const))) ?_
  intro x
  have hs : (finiteSums b : Set F) ⊆ {v : F | pureTensor (a x) v ∈ D} := by
    rintro _ ⟨n,z,y,rfl⟩
    change CompletedTensor.pure (a x) _ ∈ D
    rw [map_sum]
    exact (finiteSums t).le_topologicalClosure ⟨n,fun i ↦ (x,z i),y,rfl⟩
  exact closure_minimal hs
    (hc.preimage (continuous_pureTensor.comp (continuous_const.prodMk continuous_id))) (hb f)

end BMSZ.Analysis.Positive
