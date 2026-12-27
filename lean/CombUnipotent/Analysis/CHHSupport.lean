import CombUnipotent.Analysis.WeakRegular

/-!
# Exponential support growth using only left Haar measure

A fixed compact neighborhood T containing both the multiplier and initial
support suffices. Cover T² by m left translates of T. Multiplying this
inclusion on the right by Tⁿ bounds the next volume by m times the previous
volume. Right invariance and unimodularity play no role.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory Topology
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]

theorem chh_cover {T : Set G} (hc : IsCompact T) (ht : (1 : G) ∈ interior T) :
    ∃ m : ℕ, ∀ n : ℕ, dg.real (T ^ (n+1+1)) ≤ m * dg.real (T ^ (n+1)) := by
  let U (a : G) := (fun x ↦ a * x) ⁻¹' interior T
  have hU : T * T ⊆ ⋃ a, U a := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x⁻¹,by simpa [U] using ht⟩
  obtain ⟨s,hs⟩ := (hc.mul hc).elim_finite_subcover U
    (fun _ ↦ isOpen_interior.preimage (continuous_const.mul continuous_id)) hU
  have hpow (n : ℕ) : IsCompact (T ^ (n+1)) := by
    induction n with
    | zero => simpa using hc
    | succ n ih => rw [pow_succ]; exact ih.mul hc
  refine ⟨s.card,fun n ↦ ?_⟩
  let V (a : G) := (fun x ↦ a * x) ⁻¹' (T ^ (n+1))
  have hV : T ^ (n+1+1) ⊆ ⋃ a ∈ s, V a := by
    rw [pow_succ',pow_succ',← mul_assoc]
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hz
    obtain ⟨a,ha,hax⟩ := Set.mem_iUnion₂.mp (hs hx)
    refine Set.mem_iUnion₂.mpr ⟨a,ha,?_⟩
    change a * (x * y) ∈ T ^ (n+1)
    rw [← mul_assoc,pow_succ']
    exact Set.mul_mem_mul (interior_subset (show a * x ∈ interior T from hax)) hy
  have hVc : IsCompact (⋃ a ∈ s, V a) :=
    s.finite_toSet.isCompact_biUnion fun a _ ↦
      (Homeomorph.mulLeft a).isCompact_preimage.mpr (hpow n)
  refine (measureReal_mono hV hVc.measure_ne_top).trans
    ((measureReal_biUnion_finset_le s V).trans_eq ?_)
  have he (a : G) : dg.real (V a) = dg.real (T ^ (n+1)) := by
    unfold Measure.real V
    rw [measure_preimage_mul]
  simp [he]

theorem chh_support [LocallyCompactSpace G] {S D : Set G}
    (hS : IsCompact S) (hD : IsCompact D) :
    ∃ (L : ℕ → Set G) (A B : ℝ), 1 ≤ A ∧ 1 ≤ B ∧ D ⊆ L 0 ∧
      (∀ n, IsCompact (L n)) ∧ (∀ n, L n ⊆ L (n+1)) ∧
      (∀ n, ∀ x ∈ S, ∀ y ∈ L n, x*y ∈ L (n+1)) ∧
      ∀ n, dg.real (L n) ≤ A * B^n := by
  obtain ⟨K,hK,h⟩ := exists_compact_mem_nhds (1 : G)
  let T := K ∪ (S ∪ D)
  have hc : IsCompact T := hK.union (hS.union hD)
  have ht : (1 : G) ∈ interior T :=
    interior_mono Set.subset_union_left (mem_interior_iff_mem_nhds.mpr h)
  obtain ⟨m,hm⟩ := chh_cover dg hc ht
  let L (n : ℕ) := T ^ (n+1)
  have step (n : ℕ) (x : G) (hx : x ∈ T) (y : G) (hy : y ∈ L n) :
      x*y ∈ L (n+1) := by
    unfold L
    rw [pow_succ']
    exact Set.mul_mem_mul hx hy
  have hL : L 0 = T := pow_one _
  refine ⟨L,max 1 (dg.real T),max 1 m,le_max_left _ _,le_max_left _ _,?_,?_,?_,?_,?_⟩
  · rw [hL]
    exact fun _ hx ↦ Or.inr (Or.inr hx)
  · intro n
    induction n with
    | zero => rw [hL]; exact hc
    | succ n ih =>
      change IsCompact (T ^ (n+1+1))
      rw [pow_succ]
      exact ih.mul hc
  · intro n y hy
    simpa only [one_mul] using step n 1 (interior_subset ht) y hy
  · exact fun n x hx ↦ step n x (Or.inr (Or.inl hx))
  · intro n
    induction n with
    | zero => rw [hL,pow_zero,mul_one]; exact le_max_right _ _
    | succ n ih =>
      refine (hm n).trans ((mul_le_mul (le_max_right (1 : ℝ) (m : ℝ)) ih
        measureReal_nonneg (by positivity)).trans_eq ?_)
      rw [pow_succ]
      ring

end BMSZ.Analysis.Positive
