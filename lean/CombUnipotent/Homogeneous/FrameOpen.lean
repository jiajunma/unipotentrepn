import CombUnipotent.Homogeneous.PairOpen

/-! # One open set for every entry of the frame identity -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {C R : Type*} [CommRing C] [CommRing R] [Algebra K A] [Algebra K B]
  [Algebra K C] [Algebra K R] [Algebra K L]
variable (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A)
  [Algebra A L] [Algebra p.asIdeal.ResidueField L] [IsScalarTower A p.asIdeal.ResidueField L]
  [IsScalarTower K A L] [IsAlgClosed L] [Algebra.FiniteType K B] (π : A →ₐ[K] B)
variable {ι : Type*} [Fintype ι] (T : Matrix ι ι (B ⊗[K] B)) (U : Matrix ι ι B)

omit [Algebra.FiniteType K B] [IsAlgClosed L] in
theorem frame_equation (x y : B →ₐ[K] R) :
    let l : B →ₐ[K] B ⊗[K] B := Algebra.TensorProduct.includeLeft
    let r : B →ₐ[K] B ⊗[K] B := Algebra.TensorProduct.includeRight
    (T * U.map r).map (pairEval x y) = (U.map l).map (pairEval x y) ↔
      evaluated T x y * U.map y = U.map x := by
  intro l r
  rw [Matrix.map_mul,Matrix.map_map,Matrix.map_map]
  change evaluated T x y * U.map ((pairEval x y).comp r) =
    U.map ((pairEval x y).comp l) ↔ _
  unfold l r
  rw [pair_left,pair_right]

include hp in
theorem spread_frame (h : ∀ x y : B →ₐ[K] L, Above π x → Above π y →
      evaluated T x y * U.map y = U.map x) :
    ∃ a ∉ p.asIdeal, ∀ u v : B →ₐ[K] K, u (π a) ≠ 0 → (∀ c, u (π c) = v (π c)) →
      evaluated T u v * U.map v = U.map u := by
  let l : B →ₐ[K] B ⊗[K] B := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[K] B ⊗[K] B := Algebra.TensorProduct.includeRight
  let S := T * U.map r
  let N := U.map l
  obtain ⟨a,ha,he⟩ := spread_pair (L := L) p hp π
    (fun ij : ι × ι ↦ S ij.1 ij.2) (fun ij ↦ N ij.1 ij.2)
    (fun x y hx hy ij ↦ congrArg (fun P : Matrix ι ι L ↦ P ij.1 ij.2)
      ((frame_equation T U x y).mpr (h x y hx hy)))
  refine ⟨a,ha,fun u v hu huv ↦ (frame_equation T U u v).mp ?_⟩
  ext i j
  exact he u v hu huv (i,j)

end BMSZ.Homogeneous
