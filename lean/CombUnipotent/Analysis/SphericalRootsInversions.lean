import CombUnipotent.Analysis.SphericalRootsReflect

/-! # Suffixes of ascending words and their inversion sets -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Raw
open RootDensity Bruhat Inventory Finset

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G]
  {B K : Subgroup G} {C : Triangular.Chart B (w o)}

def Ascending : List (Letter C K) → Prop
  | [] => True
  | p::ps => 0 < p.factor.root.α (shift ps (height R)) ∧ Ascending ps

def count (ps : List (Letter C K)) (F : Forms R.rank → ℤ) :=
  ∑ i, F (fun t ↦ weights ps t i)

theorem cut_weight {r l m : ℕ} (F : Forms r → ℤ) (f : Coord r → Coord (l+m)) :
    (∑ i, F (fun t ↦ f t i)) =
      (∑ i, F (fun t ↦ (Word.cut l m (f t)).1 i)) +
      ∑ i, F (fun t ↦ (Word.cut l m (f t)).2 i) := by
  rw [← finSumFinEquiv.sum_comp (fun i ↦ F (fun t ↦ f t i)),Fintype.sum_sum_type]
  rfl

theorem partition_weight {r l m k : ℕ} (F : Forms r → ℤ) (f : Coord r → Coord (l+(m+k))) :
    (∑ i, F (fun t ↦ f t i)) =
      (∑ i, F (fun t ↦ (Word.partition l m k (f t)).1 i)) +
      ((∑ i, F (fun t ↦ (Word.partition l m k (f t)).2.1 i)) +
       ∑ i, F (fun t ↦ (Word.partition l m k (f t)).2.2 i)) := by
  rw [cut_weight F f,cut_weight F (fun t ↦ (Word.cut l (m+k) (f t)).2)]
  rfl

theorem count_cons (p : Letter C K) (ps : List (Letter C K)) (F : Forms R.rank → ℤ) :
    count (p::ps) F = count ps F +
      ((p.factor.root.m:ℤ) * F (root (shift ps) p.factor.root) +
       (p.factor.root.n:ℤ) * F (2 * root (shift ps) p.factor.root)) := by
  have h := partition_weight F (l := dim ps) (m := p.factor.root.m)
    (k := p.factor.root.n) (weights (p::ps))
  simp only [weights,MeasurableEquiv.apply_symm_apply,Finset.sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  exact h

variable (ps : List (Letter C K)) (F : Forms R.rank → ℤ)

theorem moved (h : Ascending ps) : count ps F = tally R (flip R F) (shift ps) := by
  induction ps with
  | nil =>
    have he (i : R.Positive) : flip R F (fun t ↦ R.rootVal t i) = 0 :=
      ite_eq_right (not_lt.mpr (positive_root R i).le)
    change (∑ _i : Fin 0, F 0) = ∑ i : R.Positive, flip R F (fun t ↦ R.rootVal t i)
    simp [he]
  | cons p ps ih =>
    rw [Ascending] at h
    rw [count_cons,ih h.2]
    exact (Inventory.step F (shift ps) p.factor.root h.1).symm

theorem even (he : ∀ v, F (-v) = F v) : tally R F (shift ps) = tally R F id := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hs := Inventory.reflect F (shift ps) p.factor.root
    simp only [he,sub_self,mul_zero,add_zero,sub_eq_zero] at hs
    exact hs.trans ih

theorem bounded (h : Ascending ps) : dim ps ≤ Fintype.card R.Positive := by
  have hh : count ps (fun _ ↦ 1) ≤ ∑ _i : R.Positive, (1:ℤ) := by
    rw [moved ps _ h,tally]
    refine sum_le_sum fun i _ ↦ ?_
    unfold Inventory.flip
    split <;> simp
  simp only [count,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  exact_mod_cast hh

theorem nonzero (i : R.Positive) : R.rootVal (shift ps (height R)) i ≠ 0 := by
  let F (v : Forms R.rank) : ℤ := if v (height R) = 0 then 1 else 0
  have he := even ps F (fun v ↦ by simp [F])
  have hh : tally R F id = 0 := sum_eq_zero fun j _ ↦ by simp [F,(positive_root R j).ne']
  rw [hh] at he
  have hz := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun j ↦ F (fun t ↦ R.rootVal (shift ps t) j)) (by intros; unfold F; split <;> omega)).mp he i (mem_univ _)
  simpa [F] using hz

theorem surj : Function.Surjective (shift ps) := by
  induction ps with
  | nil => exact Function.surjective_id
  | cons p ps ih => exact (Function.Involutive.surjective p.factor.root.involutive).comp ih

theorem backward (h : Ascending ps) (x : Coord R.rank) (hx : shift ps x = height R)
    (j : Fin (dim ps)) : weights ps x j < 0 := by
  let F (v : Forms R.rank) : ℤ := if v x < 0 then 0 else 1
  have he := moved ps F h
  have hh : tally R (flip R F) (shift ps) = 0 := by
    refine sum_eq_zero fun i _ ↦ ?_
    simp [Inventory.flip,F,hx,positive_root R i]
  rw [hh] at he
  have hz := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun i ↦ F (fun t ↦ weights ps t i)) (by intros; unfold F; split <;> omega)).mp he j (mem_univ _)
  simpa [F] using hz

end BMSZ.Analysis.Positive.ClassicalRoots.Raw
