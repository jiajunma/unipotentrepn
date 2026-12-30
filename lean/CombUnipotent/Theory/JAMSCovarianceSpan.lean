import CombUnipotent.Theory.JAMSCovarianceEntries
import CombUnipotent.Theory.JAMSSuccessiveForms

/-! # Extension from skew directions and diagonal inequalities -/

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

theorem covariant_cross_le {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V} (hp : ∀
    x, Positive.Nonnegative (B x x)) (x y : V) :
    2*(B x y).re ≤ (B x x).re + (B y y).re := by
  have h := (hp (x - y)).1
  have hr : (B y x).re = (B x y).re := by
    simpa only [Complex.conj_re] using congrArg Complex.re (Positive.hermitian hp x y)
  simp only [map_sub, LinearMap.sub_apply, Complex.sub_re] at h
  linarith only [h, hr]

theorem covariant_from_skews {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (g : Unitary cv z) (h : ∀ A : Signature.Sq
    (cv,z), formSkew (cv,z) A → ∀ x, X.act g (signedAction X d A x) = signedAction X d
    (Signature.projection (cv,z) g * A * Signature.projection (cv,z) g⁻¹) (X.act g x)) (A :
    Signature.Sq (cv,z)) (x : X.V) :
    X.act g (signedAction X d A x) = signedAction X d (Signature.projection (cv,z) g * A *
      Signature.projection (cv,z) g⁻¹) (X.act g x) := by
  obtain ⟨Y, Z, hY, hZ, he⟩ := unitary_skew_decomposition (g := (cv, z)) A
  rw [← he]
  exact covariant_split (X := X) (d := d) g Y Z x (h Y hY x) (h Z hZ x)

theorem covariant_matrix_lift {cv : Bool} {z : Signs} (A : Mat (z.1+z.2)) :
    ∃ Y : Signature.Sq (cv,z), unitaryColumns cv z Y = A := by
  let E : Signature.Sq (cv, z) ≃ₗ[ℂ] Mat (z.1 + z.2) :=
    Matrix.reindexLinearEquiv ℂ ℂ finSumFinEquiv finSumFinEquiv
  exact E.surjective A

theorem covariant_pair_sum {ι : Type} [Fintype ι] (b : ι → ℝ) :
    (∑ i, ∑ j, (b i + b j)) = 2 * (Fintype.card ι : ℝ) * (∑ i, b i) := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  ring

theorem covariant_reindex_action {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (g : Unitary cv z) (h : ∀ A : Signature.Sq
    (cv,z), ∀ x, X.act g (signedAction X d A x) = signedAction X d (Signature.projection (cv,z) g *
    A * Signature.projection (cv,z) g⁻¹) (X.act g x)) (A : Signature.Sq (cv,z)) (x : X.V) :
    X.act g (matrixAction X d (unitaryColumns cv z A) x) = matrixAction X d (unitaryMatrix g *
      unitaryColumns cv z A * unitaryMatrix g⁻¹) (X.act g x) := by
  rw [← covariant_columns g A]
  exact h A x

theorem covariant_scalar_product_continuous {cv : Bool} {z : Signs} (i j : Fin (z.1+z.2)) (a b :
    Fin (z.1+z.2)) :
    Continuous (fun g : Unitary cv z ↦ unitaryMatrix g⁻¹ a i * unitaryMatrix g j b) := by
  exact ((covariant_entry_continuous (cv := cv) (z := z) a i).comp continuous_inv).mul
    (covariant_entry_continuous (cv := cv) (z := z) j b)

theorem covariant_skew {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d : Family.linear.U
    (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} [SeparatingDual ℂ X.V] (hd : Differentiates unitaryMatrix X
    d) (g : Unitary cv z) (A : Signature.Sq (cv,z)) (hs : formSkew (cv,z) A) (x : X.V) :
    X.act g (signedAction X d A x) = signedAction X d (Signature.projection (cv,z) g * A *
      Signature.projection (cv,z) g⁻¹) (X.act g x) := by
  obtain ⟨c, hc, ha⟩ := covariant_line_velocity (cv := cv) (z := z) A hs
  exact conjugate_flow X c g (covariant_signed_flow hd c hc A ha)
    (covariant_signed_flow hd _ (conjugate_direction hc g) _
      (covariant_conjugate_velocity c hc A ha g)) x

theorem covariant_trace_diagonal {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V} (hp
    : ∀ x, Positive.Nonnegative (B x x)) (D : Module.End ℂ V) (r : ℝ) (hw : ∀ x y, B x (D y) =
    (r:ℂ) * B x y) (x : V) :
    (B (D x) (D x)).re = r^2 * (B x x).re := by
  rw [hw, ← Positive.hermitian hp (D x) x, hw]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
  ring

theorem covariant_unit_expansion {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (A B : Mat (z.1+z.2)) (i j : Fin (z.1+z.2))
    (v : X.V) :
    matrixAction X d (A * Matrix.single i j (1:ℂ) * B) v = ∑ a, ∑ b, (A a i * B j b) • d
      (generator a b) v := by
  rw [covariant_matrix_expansion]
  simp only [matrix_unit_sandwich]

theorem covariant_diagonal_scalar {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V}
    (hp : ∀ x, Positive.Nonnegative (B x x)) (x : V) (c : ℂ) :
    (B (c • x) (c • x)).re = ‖c‖^2 * (B x x).re := by
  rw [map_smul, smul_eq_mul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  change (c * (conj c * B x x)).re = _
  rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem covariant_sum_expansion {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} [Fintype ι] (B
    : Positive.Form V) (u : ι → V) :
    (B (∑ i, u i) (∑ i, u i)).re = ∑ i, ∑ j, (B (u i) (u j)).re := by
  rw [map_sum (B (∑ i, u i))]
  simp only [map_sum, LinearMap.sum_apply, Complex.re_sum]
  exact Finset.sum_comm

end BMSZ.Theory.Paper.JAMS
