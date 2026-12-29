import CombUnipotent.Howe.DyadicTail

/-!
# Recovery of continuous seminorms by the dyadic comparison

At scale h the relative derivative bound is h⁻². If the resulting
comparison costs h⁻ᵐ, use cancellation of order m+1 on the target.
The errors on the domain cost just h times the original seminorm.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis.OpenCell.Frechet Filter Topology

variable {G E F : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {π : G →* (E →L[ℂ] E)} {σ : G →* (F →L[ℂ] F)}
  {n : ℕ} {D : Fin n → E →L[ℂ] E} {B : Fin n → F →L[ℂ] F}
  {T : E →L[ℂ] F} {p : Controlled σ} {q : Controlled π} {m : ℕ} {C : ℝ}

/-- Comparison on a difference of two successive smoothings. -/
theorem ScaleBound.step (a : ScaleBound T p q D m C) (hc : 0 < C)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (x y z : E) {U V : ℝ}
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hx : p.p (T x - T y) ≤ h^(m+1) * U) (hy : p.p (T x - T z) ≤ (h/2)^(m+1) * U)
    (hd : ∀ j, h * q.p (D j y) ≤ V) (he : ∀ j, h/2 * q.p (D j z) ≤ V) :
    q.p (x - y) ≤ q.p (x - z) + h * (2*C*U + 3*V) := by
  have hp : p.p (T (z-y)) ≤ h^m * (2*h*U) := by
    rw [map_sub, show T z - T y = (T x - T y) - (T x - T z) by abel]
    refine (sub_le _ _ _).trans ((add_le_add hx hy).trans ?_)
    have hl := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (half_pos hh).le (half_lt_self hh).le (m+1)) hu
    exact (add_le_add le_rfl hl).trans_eq (by ring)
  have hd' (j) : h * q.p (D j (z-y)) ≤ 3*V := by
    rw [map_sub]
    apply (mul_le_mul_of_nonneg_left (sub_le q.p _ _) hh.le).trans
    rw [mul_add]
    linarith only [hd j, he j]
  have hq := a.compare hc hh hh' (z-y) hp hd' (by positivity)
  rw [show x-y = x-z+(z-y) by abel]
  exact (map_add_le_add _ _ _).trans (add_le_add le_rfl (hq.trans_eq (by ring)))

/-- Comparison at the initial scale. -/
theorem ScaleBound.base (a : ScaleBound T p q D m C) (hc : 0 < C)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (y : E) {U V : ℝ}
    (hv : 0 ≤ V) (hp : p.p (T y) ≤ U) (hd : ∀ j, h * q.p (D j y) ≤ V) :
    q.p y ≤ C / h^m * U + h * V := by
  have hl : p.p (T y) ≤ h^m * (U / h^m) :=
    hp.trans_eq (by field_simp)
  exact (a.compare hc hh hh' y hl hd hv).trans_eq (by ring)

theorem absorb {Q P R C A K L h : ℝ} (ht : Q ≤ R + P)
    (hr : R ≤ 2*h * (2*C*A + 3*(L*Q))) (hp : P ≤ K + h*(L*Q))
    (hq : 0 ≤ Q) (hh : 7*h*L ≤ 1/2) : Q ≤ 8*h*C*A + 2*K := by
  linarith only [ht, hr, hp, mul_le_mul_of_nonneg_right hh hq]

theorem dyadic_bound (h : PowerBound T p q D)
    (S : Smoothing π D) (R : Smoothing σ B)
    (he : ∀ h x, T (S.A h x) = R.A h (T x)) :
    ∃ r : Seminorm ℂ F, Continuous r ∧ ∃ C : ℝ, 0 < C ∧ ∀ x, q.p x ≤ C * r (T x) := by
  obtain ⟨m, C, hC, a⟩ := h.scale
  obtain ⟨s, A, ha, hA⟩ := moment_estimate R p (m+1)
  obtain ⟨L, hl, hL⟩ := S.approx_bound q (m+1)
  obtain ⟨K, hk, hK⟩ := R.approx_bound p (m+1)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 ∧ 7*t*L ≤ 1/2 := by
    have hv : Tendsto (fun t : ℝ ↦ 7*t*L) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((show Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).const_mul 7).mul_const L)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
      hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht he'
    exact ⟨ht.2.le, le_of_lt he'⟩
  obtain ⟨b, hb, hsmall⟩ := (nhdsGT_basis 0).eventually_iff.mp
    (ht.and (hA.and (hL.and hK)))
  let t := b/2
  have ht₀ : 0 < t := half_pos hb
  have ht₁ : t < b := half_lt_self hb
  have hi := hsmall (show t ∈ Set.Ioo 0 b from ⟨ht₀, ht₁⟩)
  have h₂ : 0 < 8*t*C*A := by positivity
  have h₃ : 0 < 2*(C/t^m)*K := by positivity
  refine ⟨s.p + p.p, s.cont.add p.cont, 8*t*C*A + 2*(C/t^m)*K, add_pos h₂ h₃, fun x ↦ ?_⟩
  let y (u) := S.approx (m+1) u x
  have hy (u) : T (y u) = R.approx (m+1) u (T x) := S.intertwines R T he _ u x
  have hd (u : ℝ) (hu : 0 < u) (hu' : u < b) :
      p.p (T x - T (y u)) ≤ u^(m+1) * (A * s.p (T x)) ∧
      ∀ j, u * q.p (D j (y u)) ≤ L * q.p x := by
    have hi' := hsmall (show u ∈ Set.Ioo 0 b from ⟨hu, hu'⟩)
    rw [hy]
    exact ⟨(hi'.2.1 (T x)).trans_eq (by ring), (hi'.2.2.1 x).2⟩
  have hv : 0 ≤ L * q.p x := mul_nonneg hl.le (apply_nonneg _ _)
  have hu : 0 ≤ A * s.p (T x) := mul_nonneg ha.le (apply_nonneg _ _)
  have htail : q.p (x-y t) ≤ 2*t*(2*C*(A*s.p (T x)) + 3*(L*q.p x)) := by
    refine dyadic_tail (u := fun u ↦ q.p (x-y u))
      (S.tends q x _ (Nat.succ_pos m)) ?_ t ht₀ ht₁
    intro u hu₀ hu₁
    have hj := hd u hu₀ hu₁
    have hj' := hd _ (half_pos hu₀) ((half_lt_self hu₀).trans hu₁)
    exact a.step hC hu₀ (hsmall ⟨hu₀, hu₁⟩).1.1 x _ _ hu hv hj.1 hj'.1 hj.2 hj'.2
  have hp : p.p (T (y t)) ≤ K * p.p (T x) := by
    rw [hy]
    exact (hi.2.2.2 (T x)).1
  have hbase := a.base hC ht₀ hi.1.1 _ hv hp (hd t ht₀ ht₁).2
  have hx : q.p x ≤ q.p (x-y t) + q.p (y t) := by
    simpa using map_add_le_add q.p (x-y t) (y t)
  apply (absorb hx htail hbase (apply_nonneg _ _) hi.1.2).trans
  change _ ≤ _ * (s.p (T x) + p.p (T x))
  linarith only [mul_nonneg h₂.le (apply_nonneg p.p (T x)),
    mul_nonneg h₃.le (apply_nonneg s.p (T x))]

end BMSZ.Howe.Scale
