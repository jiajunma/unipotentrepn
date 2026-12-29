import CombUnipotent.Howe.TaylorEstimate

/-!
# Ordered Taylor expansion with a total degree cutoff

The derivatives remain in the order of the lifted coordinate axes.
No commutation of the infinitesimal operators is used.
-/

noncomputable section
namespace BMSZ.Howe.Scale.Taylor
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Finset

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]

def polynomial : ∀ {n : ℕ}, (Fin n → E →L[ℂ] E) → ℕ → (Fin n → ℝ) → E → E
  | 0, _, m, _, x => if m = 0 then 0 else x
  | n+1, D, m, t, x => ∑ k ∈ range m, weight k (t 0) • ((D 0)^k)
      (polynomial (fun i : Fin n ↦ D i.succ) (m-k) (fun j ↦ t j.succ) x)

end BMSZ.Howe.Scale.Taylor

namespace BMSZ.Howe.Scale.Taylor
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Finset

variable {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] {π : G →* (E →L[ℂ] E)}
  {n : ℕ}

theorem word_remainder (a : Cofinal π) (d : Fin n → ℝ → G) (D : Fin n → E →L[ℂ] E)
    (hd : ∀ i, Direction (d i)) (h : ∀ j, Generates π (d j) (D j))
    (q : Controlled π) (m : ℕ) :
    Error q.p m (fun t x ↦ π (MatrixBox.word d t) x - polynomial D m t x) := by
  induction n generalizing q m with
  | zero =>
    refine ⟨q.p,q.cont,fun t x _ ↦ ?_⟩
    cases m with
    | zero => simp [MatrixBox.word,polynomial]
    | succ m =>
      simp only [MatrixBox.word,map_one,one_apply_eq_self,polynomial,Nat.succ_ne_zero,
        ite_false,sub_self,map_zero]
      exact mul_nonneg (apply_nonneg _ _) (by positivity)
  | succ n ih =>
    let d' (j : Fin n) := d j.succ
    let D' (j : Fin n) := D j.succ
    let R (k : ℕ) (u : Fin n → ℝ) (x : E) :=
      π (MatrixBox.word d' u) x - polynomial D' (m-k) u x
    let e (k : ℕ) (t : Fin (n+1) → ℝ) (x : E) :=
      weight k (t 0) • ((D 0)^k) (R k (fun j ↦ t j.succ) x)
    have he (k : ℕ) (hk : k ∈ range m) : Error q.p m (e k) := by
      obtain ⟨p,hp⟩ := a (q.p.comp ((D 0)^k).toLinearMap) (q.cont.comp ((D 0)^k).continuous)
      have b : Error p.p (m-k) (R k) := ih d' D' (fun j ↦ hd _) (fun j ↦ h _) p (m-k)
      exact Error.project (mem_range.mp hk).le b ((D 0)^k) hp
    have hs := (first_axis d D a hd (h 0) q m).add (Error.sum _ e he)
    have hy (t : Fin (n+1) → ℝ) (x : E) :
        ∑ k ∈ range m, e k t x = partialSum (D 0) m (t 0) (π (suffix d t) x) -
          polynomial D m t x := by
      rw [partialSum,polynomial,← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      unfold e R
      rw [map_sub,smul_sub]
      rfl
    simpa only [hy,sub_add_sub_cancel] using hs

end BMSZ.Howe.Scale.Taylor
