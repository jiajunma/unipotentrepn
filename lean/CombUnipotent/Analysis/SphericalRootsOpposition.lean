import CombUnipotent.Analysis.SphericalRootsRootWord

/-! # The root inventory forces opposition, including split even orthogonal groups -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Raw
open RootDensity Bruhat

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G]
  {B K : Subgroup G} {C : Triangular.Chart B (w o)}

theorem cut_sum (l m : ℕ) (x : Coord (l+m)) :
    ∑ i, x i = (∑ i, (Word.cut l m x).1 i) + ∑ i, (Word.cut l m x).2 i := by
  rw [← finSumFinEquiv.sum_comp x,Fintype.sum_sum_type]
  rfl

theorem part_sum (l m k : ℕ) (x : Coord l) (c : ℝ) :
    ∑ i, (Word.partition l m k).symm (x,fun _ ↦ c,fun _ ↦ 2*c) i =
      (∑ i, x i) + c * Shell.dim m k := by
  have h (y : Coord (l+(m+k))) :
      ∑ i, y i = (∑ i, (Word.partition l m k y).1 i) +
        ((∑ i, (Word.partition l m k y).2.1 i) + ∑ i, (Word.partition l m k y).2.2 i) := by
    rw [cut_sum l (m+k),cut_sum m k]
    rfl
  rw [h,MeasurableEquiv.apply_symm_apply]
  simp [Shell.dim]
  ring

def pull : List (Letter C K) → (Coord R.rank →L[ℝ] ℝ) → (Coord R.rank →L[ℝ] ℝ)
  | [], ξ => ξ
  | p::ps, ξ => pull ps (ξ - (ξ p.factor.root.v) • p.factor.root.α)

theorem pull_apply (ps : List (Letter C K)) (ξ : Coord R.rank →L[ℝ] ℝ) (x : Coord R.rank) :
    pull ps ξ x = ξ (shift ps x) := by
  induction ps generalizing ξ with
  | nil => rfl
  | cons p ps ih =>
    rw [pull,ih,shift,Simple.reflect,map_sub,map_smul,smul_eq_mul,mul_comm]
    rfl

theorem shift_dual (ps : List (Letter C K)) (ξ : Coord R.rank →L[ℝ] ℝ) :
    shift ps (dual (pull ps ξ)) = dual ξ := by
  induction ps generalizing ξ with
  | nil => rfl
  | cons p ps ih =>
    rw [pull,shift,ih,p.factor.root.dual_reflect,p.factor.root.involutive]

theorem telescope (ps : List (Letter C K)) (x : Coord R.rank) :
    half R (shift ps x) = half R x - ∑ i, weights ps x i := by
  induction ps with
  | nil =>
    change half R x = half R x - ∑ i : Fin 0, (0 : ℝ)
    simp
  | cons p ps ih =>
    have he : ∑ i, weights (p::ps) x i =
        (∑ i, weights ps x i) +
          p.factor.root.α (shift ps x) * Shell.dim p.factor.root.m p.factor.root.n :=
      part_sum _ _ _ _ _
    rw [he,shift,Simple.reflect,map_sub,map_smul,p.factor.root.half_coroot,ih,smul_eq_mul,
      sub_add_eq_sub_sub]

theorem opposition (ps : List (Letter C K)) (p : Fin (dim ps) ≃ Fin n)
    (hw : ∀ t i, weights ps t i = w o t (p i)) : shift ps (height R) = -height R := by
  have hp : pull ps (half R) = -half R := by
    ext x
    change pull ps (half R) x = -(half R x)
    rw [pull_apply,telescope]
    simp only [hw,p.sum_comp (w o x),sum o]
    ring
  have hd : dual (-half R) = -dual (half R) := rfl
  have h := shift_dual ps (half R)
  rw [hp,hd,dual_half,← neg_one_smul ℝ (height R),shift_smul,neg_one_smul] at h
  exact neg_eq_iff_eq_neg.mp h

end BMSZ.Analysis.Positive.ClassicalRoots.Raw
