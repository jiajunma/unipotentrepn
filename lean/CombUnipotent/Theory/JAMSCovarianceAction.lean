import CombUnipotent.Theory.JAMSCovarianceSpan

/-! # Conjugation on the original action and bounds for its coefficients -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open BMSZ.Theory.Paper.JAMS.Family

theorem covariant_compact_images {V ι : Type} [TopologicalSpace V] [Fintype ι] (Y : ι → V → V) (hY
    : ∀ i, Continuous (Y i)) (S : Set V) (hS : IsCompact S) :
    ∃ T : Set V, IsCompact T ∧ S ⊆ T ∧ ∀ i x, x ∈ S → Y i x ∈ T := by
  refine ⟨S ∪ ⋃ i, Y i '' S, hS.union (isCompact_iUnion fun i ↦ hS.image (hY i)), Set.subset_union_left, ?_⟩
  intro i x hx
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_image_of_mem _ hx⟩)

theorem covariant_level_estimate {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V} (hp
    : ∀ x, Positive.Nonnegative (B x x)) (p q n : ℕ) (D : Module.End ℂ V) (hw : ∀ x y, B x (D y) =
    (ladderWeight p q n : ℂ) * B x y) (hl : ((n:ℝ)+1) ≤ 2 + (ladderWeight p q n)^2) (x : V) :
    ((n:ℝ)+1) * (B x x).re ≤ 2*(B x x).re + (B (D x) (D x)).re := by
  rw [covariant_trace_diagonal hp D _ hw x, ← add_mul]
  exact mul_le_mul_of_nonneg_right hl (hp x).1

theorem covariant_level_lower (p q n : ℕ) :
    ((n:ℝ)+1) ≤ 2 + (ladderWeight p q n)^2 := by
  unfold Minimal.ladderWeight
  have h : 0 ≤ ((max p q : ℕ) : ℝ) * (n : ℝ) := by positivity
  nlinarith only [h, sq_nonneg ((max p q : ℕ) : ℝ), sq_nonneg ((n : ℝ) - 1 / 2)]

theorem covariant_power_shift (n d m : ℕ) {b M : ℝ} (h : ((n:ℝ)+1)^(m+d)*b ≤ M*((n:ℝ)+1)^d) :
    ((n:ℝ)+1)^m*b ≤ M := by
  apply (mul_le_mul_iff_left₀ (pow_pos (show 0 < (n : ℝ) + 1 by positivity) d)).mp
  rw [pow_add] at h
  convert h using 1 <;> ring

theorem covariant_real_sum_bound {ι : Type} [Fintype ι] (f : ι → ι → ℝ) (b : ι → ℝ) (h : ∀ i j, 2*f
    i j ≤ b i + b j) :
    (∑ i, ∑ j, f i j) ≤ (Fintype.card ι:ℝ) * (∑ i, b i) := by
  have he : (∑ i, ∑ j, 2 * f i j) ≤ ∑ i, ∑ j, (b i + b j) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j
  simp only [← Finset.mul_sum, covariant_pair_sum] at he
  linarith only [he]

theorem covariant_square_bound {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V} (hp :
    ∀ x, Positive.Nonnegative (B x x)) (x : V) (a : ℂ) {M : ℝ} (h : ‖a‖ ≤ M) (he : (B (a • x) (a •
    x)).re = ‖a‖^2 * (B x x).re) :
    (B (a • x) (a • x)).re ≤ M^2 * (B x x).re := by
  rw [he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (hp x).1

theorem unitary_backward_entries {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (h : ∀ (g : Unitary cv z) (A : Mat
    (z.1+z.2)) (x : X.V), X.act g (matrixAction X d A x) = matrixAction X d (unitaryMatrix g * A *
    unitaryMatrix g⁻¹) (X.act g x)) (g : Unitary cv z) (i j : Fin (z.1+z.2)) (x : X.V) :
    d (generator i j) (X.act g x) = ∑ a, ∑ b, (unitaryMatrix g⁻¹ a i * unitaryMatrix g j b) •
      X.act g (d (generator a b) x) := by
  let T := matrixAction X d (unitaryMatrix g⁻¹ * Matrix.single i j 1 * unitaryMatrix g)
  have hT (y : X.V) : X.act g⁻¹ (d (generator i j) y) = T (X.act g⁻¹ y) := by
    have he := h g⁻¹ (Matrix.single i j 1) y
    rw [inv_inv] at he
    exact he
  rw [covariant_transport_back g _ _ hT x]
  dsimp only [T]
  rw [covariant_unit_expansion]
  simp only [map_sum,map_smul]

theorem unitary_forward_entries {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (h : ∀ (g : Unitary cv z) (A : Mat
    (z.1+z.2)) (x : X.V), X.act g (matrixAction X d A x) = matrixAction X d (unitaryMatrix g * A *
    unitaryMatrix g⁻¹) (X.act g x)) (g : Unitary cv z) (i j : Fin (z.1+z.2)) (x : X.V) :
    X.act g (d (generator i j) x) = ∑ a, ∑ b, (unitaryMatrix g a i * unitaryMatrix g⁻¹ j b) • d
      (generator a b) (X.act g x) := by
  have he := h g (Matrix.single i j 1) x
  rw [covariant_unit_expansion] at he
  exact he

theorem unitary_matrix_covariance {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hc : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) (g : Unitary cv z) (A : Mat (z.1+z.2)) (x : X.V) :
    X.act g (matrixAction X d A x) = matrixAction X d (unitaryMatrix g * A * unitaryMatrix g⁻¹)
      (X.act g x) := by
  haveI : PolynormableSpace ℂ X.V := hc.1
  haveI : SeparatingDual ℂ X.V := SectionTen.Moment.separating
  obtain ⟨Y, rfl⟩ := covariant_matrix_lift (cv := cv) (z := z) A
  exact covariant_reindex_action (X := X) (d := d) g
    (covariant_from_skews g (covariant_skew hd g)) Y x

theorem unitary_trace_coefficients {cv : Bool} {z : Signs} {p : ℕ} (a : Fin p → Fin (z.1+z.2)) (C :
    Set (Unitary cv z)) (hC : IsCompact C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ C, ∀ (u : Fin p × Fin (z.1+z.2) × Fin (z.1+z.2)) , ‖unitaryMatrix g⁻¹
      u.2.1 (a u.1) * unitaryMatrix g (a u.1) u.2.2‖ ≤ M := by
  exact covariant_coefficient_bound (fun u : Fin p × Fin (z.1+z.2) × Fin (z.1+z.2) ↦ fun g : Unitary cv z ↦ unitaryMatrix g⁻¹ u.2.1 (a u.1) * unitaryMatrix g (a u.1) u.2.2)
    (fun u ↦ covariant_scalar_product_continuous _ _ _ _) hC

theorem unitary_trace_expansion {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (h : ∀ (g : Unitary cv z) (i j : Fin
    (z.1+z.2)) (x : X.V), d (generator i j) (X.act g x) = ∑ a, ∑ b, (unitaryMatrix g⁻¹ a i *
    unitaryMatrix g j b) • X.act g (d (generator a b) x)) {p : ℕ} (a : Fin p → Fin (z.1+z.2)) (g :
    Unitary cv z) (x : X.V) :
    blockSum (fun i j ↦ d (generator i j)) a (X.act g x) = ∑ u : Fin p × Fin (z.1+z.2) × Fin
      (z.1+z.2), (unitaryMatrix g⁻¹ u.2.1 (a u.1) * unitaryMatrix g (a u.1) u.2.2) • X.act g (d
      (generator u.2.1 u.2.2) x) := by
  unfold blockSum
  simp only [LinearMap.sum_apply, Fintype.sum_prod_type, h]

end BMSZ.Theory.Paper.JAMS
