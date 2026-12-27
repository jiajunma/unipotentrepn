import CombUnipotent.Analysis.SphericalRootsConjugate

/-! # The global adjoint representation in the coordinates of the polar formula -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Directions
open RootDensity Real Polar Polar.Tangent Matrix

variable {R : Signature} {m : ℕ}
  {H B : Type*} [Group H] [TopologicalSpace H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {T : Frame R m K B}
  {a : Coord R.rank → H} (D : Directions T a)

include D in
theorem action_val (g : H) (v : Space R m) :
    T.Φ (rotation T.ρ T.Φ T.read g *ᵥ v) = T.ρ g⁻¹ * T.Φ v * T.ρ g := by
  obtain ⟨u,hu⟩ := D.stable g v
  rw [rotation_apply,← hu,T.read_apply]

def hom : H →* Matrix (Axes R m) (Axes R m) ℝ where
  toFun g := rotation T.ρ T.Φ T.read g⁻¹
  map_one' := by
    apply Matrix.mulVec_injective
    funext v
    rw [rotation_apply,inv_one,inv_one,map_one,one_mul,mul_one,T.read_apply,one_mulVec]
  map_mul' g x := by
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec,rotation_apply,rotation_apply,D.action_val]
    simp only [_root_.mul_inv_rev,map_mul,inv_inv,mul_assoc]

theorem conjugate (g : H) (v : Space R m) :
    T.Φ (D.hom g *ᵥ v) = T.ρ g * T.Φ v * T.ρ g⁻¹ := by
  change T.Φ (rotation T.ρ T.Φ T.read g⁻¹ *ᵥ v) = _
  rw [D.action_val,inv_inv]

variable [IsTopologicalGroup H]

theorem cont : Continuous D.hom :=
  (rotation_cont _ T.Φ T.read T.continuous).comp continuous_inv

def weights (t : Coord R.rank) : Axes R m → ℝ
  | .inl (.inl (.inl i)) => -R.rootVal t i
  | .inl (.inl (.inr i)) => R.rootVal t i
  | _ => 0

omit [IsTopologicalGroup H] in
theorem hom_axis (t : Coord R.rank) :
    D.hom (a t) = Matrix.diagonal (fun i ↦ exp (weights (m := m) t i)) := by
  apply Matrix.mulVec_injective
  funext v
  change rotation T.ρ T.Φ T.read (a t)⁻¹ *ᵥ v = _
  rw [← D.neg,rotation_apply,mul_assoc,D.scales,← mul_assoc,← map_mul,inv_mul_cancel,
    map_one,one_mul,T.read_apply]
  ext i
  rw [mulVec_diagonal]
  have he (i : R.Positive) : R.rootVal (-t) i = -R.rootVal t i :=
    map_neg (R.rootLin i) _
  rcases i with (((i|i)|i)|i) <;> simp [action,weights,he]

variable {n : ℕ} (o : Order R n)

def reindex (m : ℕ) : Index n (m+R.rank) ≃ Axes R m :=
  (Equiv.sumCongr o (Equiv.sumCongr o finSumFinEquiv.symm)).trans
    ((Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _).symm))

theorem ambient_val (t : Coord R.rank) (i : Index n (m+R.rank)) :
    weights t (reindex o m i) = ambient o (m+R.rank) t i := by
  rcases i with i|(i|i)
  · rfl
  · rfl
  · obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    simp only [reindex,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,Equiv.symm_apply_apply]
    cases i <;> rfl

def representation : H →* Full n (m+R.rank) where
  toFun g := (D.hom g).submatrix (reindex o m) (reindex o m)
  map_one' := by rw [map_one,submatrix_one_equiv]
  map_mul' g h := by rw [map_mul,submatrix_mul_equiv]

theorem continuous : Continuous (D.representation o) := by
  apply continuous_matrix
  intro i j
  exact (continuous_apply_apply (ρ := fun _ _ ↦ ℝ) (reindex o m i) (reindex o m j)).comp D.cont

omit [IsTopologicalGroup H] in
theorem diagonal (t : Coord R.rank) :
    D.representation o (a t) = Matrix.diagonal (fun i ↦ exp (ambient o (m+R.rank) t i)) := by
  change (D.hom _).submatrix _ _ = _
  rw [D.hom_axis,submatrix_diagonal _ _ (reindex o m).injective]
  simp only [Function.comp_def,ambient_val]

def Orthogonal (T : Frame R m K B) : Prop :=
  ∀ k : K, (rotation T.ρ T.Φ T.read k)ᵀ * rotation T.ρ T.Φ T.read k = 1

omit [IsTopologicalGroup H] in
theorem orthogonal (ho : Orthogonal T) (k : K) :
    (D.representation o k)ᵀ * D.representation o k = 1 := by
  have hk : (D.hom k)ᵀ * D.hom k = 1 := ho k⁻¹
  change ((D.hom _).submatrix _ _)ᵀ * (D.hom _).submatrix _ _ = _
  rw [transpose_submatrix,submatrix_mul_equiv,hk,submatrix_one_equiv]

end BMSZ.Analysis.Positive.ClassicalRoots.Directions
