import CombUnipotent.Theory.JAMSMinorTransfer
import CombUnipotent.Theory.JAMSCompactScalar
import CombUnipotent.Theory.JAMSQuaternionCompact
import CombUnipotent.Theory.JAMSCompactSquares
import CombUnipotent.Theory.JAMSRealTwo

/-! # A common peak for both compact quaternionic directions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate

theorem compact_pair_peak_sum {ι : Type} [Fintype ι] {V : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] (P Q : ι → ι → Module.End ℂ V) (v : V) (L : V →L[ℂ] ℂ) (hP : ∀ i j, (L ((P
    i j) ((P i j) v))).re ≤ 0) (hQ : ∀ i j, (L ((Q i j) ((Q i j) v))).re ≤ 0) :
    (L ((∑ i, ∑ j, (P i j * P i j + Q i j * Q i j)) v)).re ≤ 0 := by
  simp only [LinearMap.sum_apply, LinearMap.add_apply, Module.End.mul_apply, map_sum, map_add, Complex.re_sum, Complex.add_re]
  exact Finset.sum_nonpos (fun i _ ↦ Finset.sum_nonpos (fun j _ ↦ add_nonpos (hP i j) (hQ i j)))

theorem compact_pair_scalar_value {ι : Type} [Fintype ι] {V : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] (P Q : ι → ι → Module.End ℂ V) (v : V) (L : V →L[ℂ] ℂ) (z : ℂ) (hz : (∑ i,
    ∑ j, (P i j * P i j + Q i j * Q i j)) = z • (1 : Module.End ℂ V)) (hl : L v = 1) :
    (L ((∑ i, ∑ j, (P i j * P i j + Q i j * Q i j)) v)).re = z.re := by
  rw [hz, LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul, hl, mul_one]

theorem quaternion_common_peak {m : ℕ} {X : Action (QuaternionGL m)} [Nontrivial X.V]
    [SeparatingDual ℂ X.V] (ho : ∀ v, Continuous fun g ↦ X.act g v) :
    ∃ (K : Set (QuaternionGL m)) (v : X.V) (L : X.V →L[ℂ] ℂ), L v = 1 ∧ (∀ g, (∀ k ∈ K, k*g ∈ K)
      → (L (X.act g v)).re ≤ (L v).re) ∧ ∀ i j : Fin (m+m), CompactVelocity K (compactP
      (exchange m) polarity singleEntry i j) ∧ CompactVelocity K (compactQ (exchange m) polarity
      singleEntry i j) := by
  obtain ⟨K, hc, h1, paths⟩ := quaternion_compact_paths m
  obtain ⟨v, L, hL, hp⟩ := peak_coefficient X ho hc h1
  exact ⟨K, v, L, hL, hp, paths⟩

theorem quaternion_image_p {G : Type} [Group G] {n : ℕ} (X : Action G) (d : Family.linear.U n →ₐ[ℂ]
    Module.End ℂ X.V) (b : Equiv.Perm (Fin n)) (s : Fin n → ℂ) (i j : Fin n) :
    matrixAction X d (compactP b s singleEntry i j) = compactP b s (fun i j ↦ d (generator i j))
      i j := by
  simp only [compactP, symplecticEntry, map_sub, map_add, map_smul] <;> rfl

theorem quaternion_image_q {G : Type} [Group G] {n : ℕ} (X : Action G) (d : Family.linear.U n →ₐ[ℂ]
    Module.End ℂ X.V) (b : Equiv.Perm (Fin n)) (s : Fin n → ℂ) (i j : Fin n) :
    matrixAction X d (compactQ b s singleEntry i j) = compactQ b s (fun i j ↦ d (generator i j))
      i j := by
  simp only [compactQ, symplecticEntry, map_sub, map_add, map_smul] <;> rfl

theorem quaternion_special_sum {m : ℕ} (hm : 0 < m) {V : Type} [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] {d : Family.linear.U (m + m) →ₐ[ℂ] Module.End ℂ V} (hk : Family.Killed
    (linearValues [m+m-1,1]) d) :
    (∑ i, ∑ j, (compactP (exchange m) polarity (fun i j ↦ d (generator i j)) i j * compactP
      (exchange m) polarity (fun i j ↦ d (generator i j)) i j + compactQ (exchange m) polarity
      (fun i j ↦ d (generator i j)) i j * compactQ (exchange m) polarity (fun i j ↦ d (generator
      i j)) i j)) = (2 * ((m+m : ℕ) : ℂ) - 8 * scalar (m+m) (linearValues [m+m-1,1])) • (1 :
      Module.End ℂ V) := by
  have hn : 2 ≤ m + m := by omega
  have h : ([m + m - 1, 1] : List ℕ).sum = m + m := by
    simp only [List.sum_cons, List.sum_nil, add_zero]
    omega
  exact compact_action_sum (exchange m) polarity exchange_twice exchange_polarity polarity_square h hk (killed_minor hn hk)

theorem quaternion_velocity_peak {m : ℕ} {X : Action (QuaternionGL m)} {d : Family.linear.U (m + m)
    →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates quaternionMatrix X d) {K : Set (QuaternionGL m)}
    (v : X.V) (L : X.V →L[ℂ] ℂ) (hpeak : ∀ g : QuaternionGL m, (∀ k ∈ K, k * g ∈ K) → (L (X.act g
    v)).re ≤ (L v).re) {Z : Mat (m+m)} (hZ : CompactVelocity K Z) :
    (L ((matrixAction X d Z) ((matrixAction X d Z) v))).re ≤ 0 := by
  obtain ⟨c, hc, hder, hk⟩ := hZ
  exact weak_square_nonpos (matrix_flow hd c hc Z hder) v L (fun t ↦ hpeak (c t) (hk t))

end BMSZ.Theory.Paper.JAMS
