import CombUnipotent.Homogeneous.MatrixSpecialization
import CombUnipotent.Homogeneous.TriplePoints

/-! # Transferring the closed-fibre identities to geometric points -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {C R : Type*} [CommRing C] [CommRing R] [Algebra K A] [Algebra K B]
  [Algebra K C] [Algebra K R] [Algebra K L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (π : A →ₐ[K] B) (T : Matrix ι ι (B ⊗[K] B)) [Algebra.FiniteType K B] [IsAlgClosed K]

omit [Fintype ι] in
/-- The identity on closed points implies the identity on points over
an arbitrary extension. -/
theorem cocycle_diagonal (h : ∀ u : B →ₐ[K] K, evaluated T u u = 1) (x : B →ₐ[K] L) :
    evaluated T x x = 1 := by
  let i := AlgHom.id K B
  have he : (evaluated T i i).map x = (1 : Matrix ι ι B).map x := by
    apply matrix_transfer x
    intro ψ _
    rw [eval_comp,h]
    simp
  rw [eval_comp] at he
  simpa [i] using he

/-- The two composable arrows must be specialized together. This
preserves their common middle lift and all equations from the base. -/
theorem cocycle_transfer (h : PointCocycle π T K) : PointCocycle π T L := by
  refine ⟨cocycle_diagonal T h.1,?_⟩
  intro x y z hxy hyz
  obtain ⟨a,b,c,φ,rfl,rfl,rfl⟩ := triple_points x y z
  have : Algebra.FiniteType K (B ⊗[K] B) := finite_pair
  have : Algebra.FiniteType K ((B ⊗[K] B) ⊗[K] B) := finite_pair
  rw [← eval_comp,← eval_comp,← eval_comp,← Matrix.map_mul]
  apply matrix_transfer φ
  intro ψ hψ
  rw [Matrix.map_mul,eval_comp,eval_comp,eval_comp]
  exact h.2 _ _ _ (fun u ↦ hψ _ _ (hxy u)) (fun u ↦ hψ _ _ (hyz u))

variable [Algebra A L]

/-- In particular the identity and composition laws on a fixed
geometric fibre follow from the equations on the original field. -/
theorem fibre_cocycle (h : PointCocycle π T K) :
    FibreCocycle (fun x y : {φ : B →ₐ[K] L // Above π φ} ↦ evaluated T x.val y.val) := by
  have ht := cocycle_transfer (L := L) π T h
  exact ⟨fun x ↦ ht.1 x.val,fun x y z ↦ ht.2 _ _ _
    (fun a ↦ (x.property a).trans (y.property a).symm)
    (fun a ↦ (y.property a).trans (z.property a).symm)⟩

end BMSZ.Homogeneous
