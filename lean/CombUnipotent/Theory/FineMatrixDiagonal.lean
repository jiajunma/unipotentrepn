import CombUnipotent.Theory.FineMatrixFrame

/-! # The determinant-one diagonal lift including the anisotropic line -/

noncomputable section

namespace BMSZ.Theory.FineMatrix
open BMSZ.Orbit
open GLUnitary (standard)
open GoodUnitary (Slots)
open ClassicalSpace (Coord)
open Matrix
open scoped Classical ComplexConjugate

variable {n : ℕ}

/-- Orthogonality and reality of a coordinate transformation. -/
structure RealO (n : ℕ) where
  op : Coord n ≃ₗ[ℂ] Coord n
  dot : ∀ x y, op x ⬝ᵥ op y = x ⬝ᵥ y
  commute : ∀ x, star (op x) = op (star x)
  det : LinearMap.det op.toLinearMap * LinearMap.det op.toLinearMap = 1

namespace RealO

/-- Complexification of a real orthogonal matrix. -/
def fromMatrix (M : Matrix (Fin n) (Fin n) ℝ) (hM : M ∈ Matrix.orthogonalGroup _ ℝ) :
    RealO n := by
  let A := M.map Complex.ofReal
  have ht : Aᵀ * A = 1 := by
    change (Complex.ofRealHom.mapMatrix Mᵀ) * (Complex.ofRealHom.mapMatrix M) = 1
    rw [← map_mul,(Matrix.mem_orthogonalGroup_iff' _ _).mp hM,map_one]
  have hu : A * Aᵀ = 1 := by
    change (Complex.ofRealHom.mapMatrix M) * (Complex.ofRealHom.mapMatrix Mᵀ) = 1
    rw [← map_mul,(Matrix.mem_orthogonalGroup_iff _ _).mp hM,map_one]
  let g : Coord n ≃ₗ[ℂ] Coord n := LinearEquiv.ofLinearMap A.mulVecLin Aᵀ.mulVecLin
    (by rw [← Matrix.mulVecLin_mul,hu,Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul,ht,Matrix.mulVecLin_one])
  refine ⟨g,?_,?_,?_⟩
  · intro x y
    change (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = _
    rw [Matrix.dotProduct_mulVec,← Matrix.vecMul_transpose,Matrix.vecMul_vecMul,ht,
      Matrix.vecMul_one]
  · intro x
    have hc : Aᴴ = Aᵀ := by
      ext i j
      simp [A]
    change star (A *ᵥ x) = A *ᵥ star x
    rw [Matrix.star_mulVec,hc,Matrix.vecMul_transpose]
  · change LinearMap.det A.mulVecLin * LinearMap.det A.mulVecLin = 1
    rw [Matrix.det_mulVecLin]
    simpa only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] using congrArg Matrix.det ht

/-- Splitting off the last coordinates for the anisotropic space. -/
def split (n r : ℕ) : Coord (n+r) ≃ₗ[ℂ] Coord n × Coord r where
  toFun x := (fun i ↦ x (i.castAdd r), fun j ↦ x (j.natAdd n))
  invFun p := Fin.addCases p.1 p.2
  left_inv x := by
    funext i
    cases i using Fin.addCases <;> simp
  right_inv p := by
    ext i <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (r : ℕ)

theorem split_dot (x y : Coord (n+r)) :
    x ⬝ᵥ y =
      (split n r x).1 ⬝ᵥ (split n r y).1 + (split n r x).2 ⬝ᵥ (split n r y).2 :=
  Fin.sum_univ_add _

theorem split_star (x : Coord (n+r)) : split n r (star x) = star (split n r x) := rfl

/-- Append zero coordinates to the vectors of the isotropic diagonal. -/
def pad (n r : ℕ) : Coord n →ₗ[ℂ] Coord (n+r) :=
  (split n r).symm.toLinearMap.comp (LinearMap.inl ℂ _ _)

theorem split_pad (x : Coord n) : split n r (pad n r x) = (x,0) :=
  (split n r).apply_symm_apply _

theorem pad_dot (x y : Coord n) : pad n r x ⬝ᵥ pad n r y = x ⬝ᵥ y := by
  rw [split_dot r,split_pad,split_pad]
  simp

theorem pad_star (x : Coord n) : star (pad n r x) = pad n r (star x) := by
  apply (split n r).injective
  rw [split_star,split_pad,split_pad]
  exact Prod.ext rfl (star_zero _)

variable (g : RealO n)

/-- Orthogonal extension by the identity on the spare coordinates. -/
def extend : Coord (n+r) ≃ₗ[ℂ] Coord (n+r) :=
  (split n r).trans ((g.op.prodCongr (LinearEquiv.refl ℂ (Coord r))).trans (split n r).symm)

theorem split_extend (x : Coord (n+r)) :
    split n r (g.extend r x) = (g.op (split n r x).1,(split n r x).2) :=
  (split n r).apply_symm_apply _

theorem extend_dot (x y : Coord (n+r)) : g.extend r x ⬝ᵥ g.extend r y = x ⬝ᵥ y := by
  rw [split_dot r,split_dot r x,split_extend,split_extend]
  exact congrArg (· + ((split n r x).2 ⬝ᵥ (split n r y).2)) (g.dot _ _)

theorem extend_star (x : Coord (n+r)) : star (g.extend r x) = g.extend r (star x) := by
  apply (split n r).injective
  rw [split_star,split_extend,split_extend,split_star]
  exact Prod.ext (g.commute _) rfl

theorem extend_pad (x : Coord n) : g.extend r (pad n r x) = pad n r (g.op x) := by
  apply (split n r).injective
  rw [split_extend,split_pad,split_pad]

theorem extend_det :
    LinearMap.det (g.extend r).toLinearMap = LinearMap.det g.op.toLinearMap := by
  let T := g.op.toLinearMap.prodMap (LinearMap.id : Module.End ℂ (Coord r))
  calc
    _ = LinearMap.det T := LinearMap.det_conj T (split n r).symm
    _ = _ := by
      unfold T
      rw [LinearMap.det_prodMap,LinearMap.det_id,mul_one]

end RealO

end BMSZ.Theory.FineMatrix
