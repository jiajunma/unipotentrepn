import CombUnipotent.Howe.HarishPieces

/-! # The normalized triangle in either half of the matrix diagonal -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest AdjointSpace UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

open BMSZ.Theory.GoodOscillator

variable (f : Family) (j : Fin (n/2) → Fin n)

def matrixTriangle :
    Triangle (LinearMap.range (matrixLetter f n)) (n/2) where
  upper := (aboveLines f n).map (matrixLetter f n)
  lower := (belowLines f n).map (matrixLetter f n)
  torus := LinearMap.range (diagonalLetter f n)
  pos := by rintro _ ⟨x,_,rfl⟩; exact LinearMap.mem_range_self _ _
  neg := by rintro _ ⟨x,_,rfl⟩; exact LinearMap.mem_range_self _ _
  diag := by rintro _ ⟨t,rfl⟩; exact LinearMap.mem_range_self _ t.val
  decompose := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨p,hp,m,hm,t,rfl⟩ := split_matrix x
    refine ⟨⟨_,Submodule.mem_map_of_mem hp⟩,⟨_,Submodule.mem_map_of_mem hm⟩,
      ⟨_,LinearMap.mem_range_self _ t⟩,?_⟩
    rw [map_add,map_add]
    rfl
  coordinates := LinearMap.pi (fun i ↦ (cartanCoordinate f (j i)).comp
    (diagonalRead f n).toLinearMap)
  rho := ((matrixRoots f n).rho : Dual ℂ (matrixDiagonal f n)).comp
    (diagonalRead f n).toLinearMap

theorem matrixTriangle_upper (x : f.Lie n) :
    matrixLetter f n x ∈ (matrixTriangle f j).upper ↔ Upper x.val := by
  constructor
  · rintro ⟨y,hy,he⟩
    rw [← matrixLetter_injective f n he]
    exact hy
  · intro h
    exact ⟨x,h,rfl⟩

theorem matrixTriangle_lower (x : f.Lie n) :
    matrixLetter f n x ∈ (matrixTriangle f j).lower ↔ Lower x.val := by
  constructor
  · rintro ⟨y,hy,he⟩
    rw [← matrixLetter_injective f n he]
    exact hy
  · intro h
    exact ⟨x,h,rfl⟩

theorem matrixTriangle_torus (x : f.Lie n) :
    matrixLetter f n x ∈ (matrixTriangle f j).torus ↔ Toral x.val := by
  constructor
  · rintro ⟨t,he⟩
    have e : t.val = x := matrixLetter_injective f n he
    rw [← e]
    exact fun _ _ h ↦ (show t.val.val.IsDiag from t.prop) h
  · intro h
    exact ⟨⟨x,show x.val.IsDiag from fun {i k} e ↦ h i k e⟩,rfl⟩

theorem matrixTriangle_read (t : (matrixTriangle f j).torus) (x : f.Lie n)
    (h : matrixLetter f n x = t.val) (i : Fin (n/2)) :
    (matrixTriangle f j).coordinates t i = x.val (j i) (j i) := by
  have he : (diagonalRead f n t).val = x :=
    matrixLetter_injective f n ((diagonalRead_val t).trans h.symm)
  change (diagonalRead f n t).val.val (j i) (j i) = _
  rw [he]

def indexWeight (l : List ℂ) : Dual ℂ (matrixDiagonal f n) :=
  ∑ i, (l.getD i.val 0) • cartanCoordinate f (j i)

theorem indexWeight_apply (l : List ℂ) (H : matrixDiagonal f n) :
    indexWeight f j l H = ∑ i, l.getD i.val 0 * H.val.val (j i) (j i) := by
  rw [indexWeight,LinearMap.sum_apply]
  rfl

theorem matrixTriangle_weight (l : List ℂ) (t : (matrixTriangle f j).torus) :
    (matrixTriangle f j).weight l t = indexWeight f j l (diagonalRead f n t) := by
  rw [indexWeight_apply]
  rfl

end BMSZ.Theory.Paper.JAMS.Family
