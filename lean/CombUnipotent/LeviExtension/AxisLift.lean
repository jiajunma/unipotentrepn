import CombUnipotent.LeviExtension.AxisRetraction

/-! # Lifting point values in a shifted graded submodule -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Columns
open MvPolynomial

variable {ι : Type} [Fintype ι] {r : ι → ℕ} {A : Submodule Plane (ι → Plane)}
  {u v : Plane} {p : Fin 2 → ℂ}

/-- Multiply each homogeneous piece by a different power of the
surviving coordinate to put them all in one common degree. -/
theorem common_degree (h : Coordinates u v p) (hg : GradedBlock r A) {y : ι → Plane}
    (hy : y ∈ A) :
    ∃ (N : ℕ) (z : ι → Plane), z ∈ A ∧
      ∀ i, u ^ r i * project u p (z i) = u ^ N * C (eval p (y i)) := by
  obtain ⟨N,hN⟩ := piece_sum r y
  refine ⟨N,∑ k ∈ Finset.range N, u ^ (N-k) • piece r k y,
    A.sum_mem fun k _ ↦ A.smul_mem _ (hg y hy k),fun i ↦ ?_⟩
  have hi := congrFun hN i
  rw [Finset.sum_apply] at hi
  rw [Finset.sum_apply,← hi,map_sum,map_sum,map_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Pi.smul_apply,smul_eq_mul,map_mul,map_pow,h.fixed,mul_left_comm]
  unfold piece
  rw [project_component,← mul_assoc,← pow_add,Nat.sub_add_cancel (Finset.mem_range.mp hk).le]

theorem basis_lift [DecidableEq ι] (h : Coordinates u v p) (hg : GradedBlock r A)
    {y : ι → Plane} (hy : y ∈ A) (i : ι)
    (he : (fun j ↦ eval p (y j)) = Pi.single i 1) :
    ∃ (n : ℕ) (w : ι → Plane), u ^ n • Pi.single i (1 : Plane) - v • w ∈ A := by
  obtain ⟨N,z,hz,hs⟩ := common_degree h hg hy
  let q := u ^ r i • z
  have hp (j : ι) : project u p (q j) = (u ^ N • Pi.single i (1 : Plane)) j := by
    have hj := hs j
    rw [show eval p (y j) = _ from congrFun he j] at hj
    by_cases eq : j = i
    · subst j
      simpa [q,h.fixed] using hj
    · rw [Pi.single_eq_of_ne eq,map_zero,mul_zero] at hj
      have e := (mul_eq_zero.mp hj).resolve_left (pow_ne_zero _ h.nonzero)
      simp [q,e,eq]
  have hd (j : ι) : v ∣ (u ^ N • Pi.single i (1 : Plane)) j - q j := by
    rw [← hp,← neg_sub]
    exact dvd_neg.mpr (h.divides (q j))
  choose w hw using hd
  refine ⟨N,w,?_⟩
  have e : u ^ N • Pi.single i (1 : Plane) - q = v • w := funext hw
  rw [← e,sub_sub_cancel]
  exact A.smul_mem _ hz

end BMSZ.Theory.LeviExtension.Columns
