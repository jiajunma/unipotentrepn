import CombUnipotent.Analysis.SphericalRootsRewrite

/-! # The torus action on an arbitrary word, including central rank-one coordinates -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Raw
open RootDensity MeasureTheory Bruhat

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G]
  {B K : Subgroup G} {C : Triangular.Chart B (w o)}

theorem parts {l m k : ℕ} (i : Fin l) (j : Fin m) (a : Fin k)
    (x : Coord (l+(m+k))) :
    (Word.partition l m k x).1 i = x (finSumFinEquiv (.inl i)) ∧
    (Word.partition l m k x).2.1 j =
      x (finSumFinEquiv (.inr (finSumFinEquiv (.inl j)))) ∧
    (Word.partition l m k x).2.2 a =
      x (finSumFinEquiv (.inr (finSumFinEquiv (.inr a)))) :=
  ⟨rfl,rfl,rfl⟩

theorem part_zero (l m k : ℕ) : Word.partition l m k 0 = (0,0) := rfl

theorem continuous_partition (l m k : ℕ) : Continuous (Word.partition l m k) := by
  exact (continuous_pi (fun i ↦ continuous_apply (finSumFinEquiv (.inl i)))).prodMk
    ((continuous_pi (fun j ↦ continuous_apply (finSumFinEquiv (.inr (finSumFinEquiv (.inl j)))))).prodMk
      (continuous_pi (fun a ↦ continuous_apply (finSumFinEquiv (.inr (finSumFinEquiv (.inr a)))))))

theorem part_dilate {l m k : ℕ} (t x : Coord (l+(m+k))) :
    Word.partition l m k (dilate t x) =
      (dilate (Word.partition l m k t).1 (Word.partition l m k x).1,
       dilate (Word.partition l m k t).2.1 (Word.partition l m k x).2.1,
       dilate (Word.partition l m k t).2.2 (Word.partition l m k x).2.2) := rfl

theorem part_scale (l m k : ℕ) (t : Coord l) (s : ℝ) (x : Coord (l+(m+k))) :
    Word.partition l m k (dilate ((Word.partition l m k).symm
      (t,fun _ ↦ s,fun _ ↦ 2*s)) x) =
    (dilate t (Word.partition l m k x).1, Shell.shrink s (Word.partition l m k x).2) := by
  rw [part_dilate,MeasurableEquiv.apply_symm_apply]
  rfl

def shift : List (Letter C K) → Coord R.rank → Coord R.rank
  | [], t => t
  | p::ps, t => p.factor.root.reflect (shift ps t)

def weights : (ps : List (Letter C K)) → Coord R.rank → Coord (dim ps)
  | [], _ => 0
  | p::ps, t =>
    let s := p.factor.root.α (shift ps t)
    (Word.partition (dim ps) p.factor.root.m p.factor.root.n).symm
      (weights ps t,fun _ ↦ s,fun _ ↦ 2*s)

theorem first (p : Letter C K) (ps : List (Letter C K)) (t : Coord R.rank) (x : Coord (dim (p::ps))) :
    eval (p::ps) (dilate (weights (p::ps) t) x) =
      let y := Word.partition (dim ps) p.factor.root.m p.factor.root.n x
      (p.factor.w : G) * p.factor.u (Shell.shrink (p.factor.root.α (shift ps t)) y.2) *
        eval ps (dilate (weights ps t) y.1) := by
  let f (v : Coord (dim ps) × Shell.Space p.factor.root.m p.factor.root.n) :=
    (p.factor.w : G) * p.factor.u v.2 * eval ps v.1
  exact congrArg f (part_scale (dim ps) p.factor.root.m p.factor.root.n
    (weights ps t) (p.factor.root.α (shift ps t)) x)

theorem action (ps : List (Letter C K)) (t : Coord R.rank) (x : Coord (dim ps)) :
    eval ps x * axis C t = axis C (shift ps t) * eval ps (dilate (weights ps t) x) := by
  induction ps with
  | nil => rw [eval,eval,shift,mul_one,one_mul]
  | cons p ps ih =>
    rw [first,eval,shift]
    dsimp only
    have he := p.factor.reflect (p.factor.root.reflect (shift ps t))
    rw [p.factor.root.involutive] at he
    rw [mul_assoc _ (eval ps _),ih,← mul_assoc,← mul_assoc,← mul_assoc,he,← p.factor.scale]
    simp only [axis,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,mul_inv_cancel_left]

theorem zero_mem (ps : List (Letter C K)) : eval ps 0 ∈ K := by
  induction ps with
  | nil => exact K.one_mem
  | cons p ps ih =>
    change (p.factor.w : G) * p.factor.u 0 * eval ps 0 ∈ K
    rw [p.factor.zero,Subgroup.coe_one,mul_one]
    exact K.mul_mem p.factor.w.property ih

def weyl (ps : List (Letter C K)) : K := ⟨_,zero_mem ps⟩

theorem weyl_action (ps : List (Letter C K)) (t : Coord R.rank) :
    (weyl ps : G) * axis C t = axis C (shift ps t) * weyl ps := by
  have hz : dilate (weights ps t) 0 = 0 := by ext; simp [dilate]
  have he := action ps t 0
  rw [hz] at he
  exact he

theorem shift_smul (ps : List (Letter C K)) (c : ℝ) (t : Coord R.rank) :
    shift ps (c • t) = c • shift ps t := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [shift,ih,p.factor.root.reflect_smul,shift]

variable [IsTopologicalGroup G]

theorem continuous (ps : List (Letter C K)) : Continuous (eval ps) := by
  induction ps with
  | nil => exact continuous_const
  | cons p ps ih =>
    have hc := continuous_partition (dim ps) p.factor.root.m p.factor.root.n
    exact (continuous_const.mul (continuous_subtypeVal.comp
      (p.factor.cont.comp hc.snd))).mul (ih.comp hc.fst)

end BMSZ.Analysis.Positive.ClassicalRoots.Raw
