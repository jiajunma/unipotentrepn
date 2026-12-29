import CombUnipotent.Howe.DyadicTail

/-!
# A sequence witnessing the failure of polynomial comparison

There is no need to take the least constant at a given scale. If each
valid comparison transfers to twice the scale with a bounded factor, a
dyadic induction gives polynomial growth. Normalize the witnesses when
this transfer fails, allowing the starting scale to grow.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Filter Topology

variable {G E F : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {π : G →* (E →L[ℂ] E)} {σ : G →* (F →L[ℂ] F)}
  {n : ℕ} {D : Fin n → E →L[ℂ] E} {T : E →L[ℂ] F} {p : Controlled σ} {q : Controlled π}

def Compares (T : E →L[ℂ] F) (p : Controlled σ) (q : Controlled π)
    (D : Fin n → E →L[ℂ] E) (R C : ℝ) : Prop :=
  ∀ x, (∀ j, q.p (D j x) ≤ R * q.p x) → q.p x ≤ C * p.p (T x)

def FixedBounds (T : E →L[ℂ] F) (p : Controlled σ) (q : Controlled π)
    (D : Fin n → E →L[ℂ] E) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 < C ∧ Compares T p q D R C

theorem Compares.weaken {R C r c : ℝ} (a : Compares T p q D R C) (hr : r ≤ R)
    (hc : C ≤ c) : Compares T p q D r c := fun x hx ↦
  (a x fun j ↦ (hx j).trans (mul_le_mul_of_nonneg_right hr (apply_nonneg _ _))).trans
    (mul_le_mul_of_nonneg_right hc (apply_nonneg _ _))

theorem FixedBounds.doubling (a : FixedBounds T p q D) (N : ℕ) (M : ℝ) (hm : 1 ≤ M)
    (hd : ∀ R : ℝ, M ≤ R → ∀ C : ℝ, 0 < C → Compares T p q D (R/2) C →
      Compares T p q D R (2^N*C)) : PowerBound T p q D := by
  obtain ⟨C, hc, hC⟩ := a M (zero_le_one.trans hm)
  have hb (k : ℕ) : Compares T p q D (2^k) (C * (2^k)^N) := by
    induction k with
    | zero => simpa using hC.weaken hm le_rfl
    | succ k ih =>
      by_cases he : M ≤ (2:ℝ)^(k+1)
      · have hv := hd _ he _ (by positivity : 0 < C * (2^k)^N)
          (by simpa [pow_succ] using ih)
        rw [pow_succ, mul_pow]
        apply hv.weaken (by rw [pow_succ])
        exact le_of_eq (by ring)
      exact hC.weaken (le_of_not_ge he)
        (le_mul_of_one_le_right hc.le (one_le_pow₀ (one_le_pow₀ (by norm_num))))
  refine ⟨N, C * 2^N, by positivity, fun R hR ↦ ?_⟩
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hR (by norm_num : (1:ℝ) < 2)
  apply (hb (k+1)).weaken hk'.le
  rw [pow_succ, mul_pow, mul_comm _ ((2:ℝ)^N), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk N) (by positivity)

structure Failure (T : E →L[ℂ] F) (p : Controlled σ) (q : Controlled π)
    (D : Fin n → E →L[ℂ] E) where
  r : ℕ → ℝ
  v : ℕ → E
  C : ℕ → ℝ
  pos : ∀ i, 0 < r i
  tends : Tendsto r atTop (𝓝[>] 0)
  cost : ∀ i, 0 < C i
  norm : ∀ i, q.p (v i) = 1
  deriv : ∀ i j, q.p (D j (v i)) ≤ (r i)⁻¹
  small : Tendsto (fun i ↦ C i * p.p (T (v i))) atTop (𝓝 0)
  half : ∀ i, Compares T p q D ((r i)⁻¹/2) (C i)

theorem FixedBounds.failure (a : FixedBounds T p q D) (hn : ¬ PowerBound T p q D) :
    Nonempty (Failure T p q D) := by
  have fail (i : ℕ) : ∃ (R C : ℝ) (v : E), (i:ℝ)+1 ≤ R ∧ 0 < C ∧
      Compares T p q D (R/2) C ∧ q.p v = 1 ∧ (∀ j, q.p (D j v) ≤ R) ∧
      C * p.p (T v) ≤ (1/2:ℝ)^i := by
    have hu := mt (a.doubling i (i+1) (by simp)) hn
    unfold Compares at hu
    push Not at hu
    obtain ⟨R, hR, C, hc, hC, x, hx, h⟩ := hu
    have hp : 0 < q.p x := lt_of_le_of_lt
      (mul_nonneg (by positivity) (apply_nonneg _ _)) h
    let z : ℂ := ((q.p x : ℂ))⁻¹
    have hz : ‖z‖ = (q.p x)⁻¹ := by
      unfold z
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le]
    refine ⟨R, C, z • x, hR, hc, hC, ?_, ?_, ?_⟩
    · rw [map_smul_eq_mul, hz, inv_mul_cancel₀ hp.ne']
    · intro j
      rw [map_smul, map_smul_eq_mul, hz, inv_mul_le_iff₀ hp, mul_comm]
      exact hx j
    rw [map_smul, map_smul_eq_mul, hz, one_div, inv_pow]
    field_simp
    linarith only [h]
  choose R C v hr hc he hv hd ht using fail
  have hp (i : ℕ) : 0 < R i := (by positivity : 0 < (i:ℝ)+1).trans_le (hr i)
  have hj : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun i ↦ (le_add_of_nonneg_right zero_le_one).trans (hr i)) tendsto_natCast_atTop_atTop
  refine ⟨⟨fun i ↦ (R i)⁻¹, v, C, fun i ↦ inv_pos.mpr (hp i), tendsto_inv_atTop_nhdsGT_zero.comp hj,
    hc, hv, ?_, ?_, ?_⟩⟩
  · simpa using hd
  · exact squeeze_zero (fun i ↦ mul_nonneg (hc i).le (apply_nonneg _ _)) ht
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  simpa using he

end BMSZ.Howe.Scale
