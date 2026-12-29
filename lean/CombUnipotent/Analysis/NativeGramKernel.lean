import CombUnipotent.Analysis.NativeDiagonal

/-! # The finite family of coefficient functions and its Gram kernel -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

namespace CoefficientGram

variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup V] [Module ℂ V]
  (J : Pairing E V) (s : Finset V)

def product (x y : E) : ℂ := ∑ v ∈ s, conj (J x v) * J y v

def pair : Pairing E (Bar E) :=
  LinearMap.mk₂ ℂ (fun y x ↦ product J s (ofBar x) y)
    (by intros; simp [product, mul_add, Finset.sum_add_distrib])
    (by intros; simp [product, Finset.mul_sum, mul_left_comm])
    (by intros; simp [product, add_mul, Finset.sum_add_distrib])
    (by intros; simp [product, Finset.mul_sum, mul_assoc])

def size (x : E) : ℝ := ∑ v ∈ s, ‖J x v‖ ^ 2

omit [TopologicalSpace E] in
theorem product_self (x : E) : product J s x x = (size J s x : ℂ) := by
  unfold product size
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

omit [TopologicalSpace E] in
theorem size_nonneg (x : E) : 0 ≤ size J s x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [TopologicalSpace E] in
theorem size_pos (x : E) {v : V} (hv : v ∈ s) (h : J x v ≠ 0) : 0 < size J s x :=
  (sq_pos_of_pos (norm_pos_iff.mpr h)).trans_le
    (Finset.single_le_sum (f := fun w ↦ ‖J x w‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hv)

theorem size_cont (hc : ∀ v, Continuous fun x ↦ J x v) : Continuous (size J s) :=
  continuous_finsetSum _ fun v _ ↦ (hc v).norm.pow 2

theorem product_cont (hc : ∀ v, Continuous fun x ↦ J x v) :
    Continuous (fun z : E × E ↦ product J s z.1 z.2) :=
  continuous_finsetSum _ fun v _ ↦ ((hc v).comp continuous_fst).star.mul
    ((hc v).comp continuous_snd)

variable {G : Type} [Group G] {π : G →* (E →L[ℂ] E)}
  {p : Seminorm ℂ E} {q : Seminorm ℂ V} {f : G → ℝ} {D : ℝ}

def constant (D : ℝ) (q : Seminorm ℂ V) := ∑ v ∈ s, (D * q v)^2

theorem constant_nonneg (D : ℝ) (q : Seminorm ℂ V) : 0 ≤ constant s D q :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem estimate (h : ∀ g x v, ‖J (π g x) v‖ ≤ D * p x * q v * f g)
    (x y : E) (g t : G) :
    ‖product J s (π g x) (π t y)‖ ≤
      constant s D q * (f g * f t) * p x * p y := by
  unfold product constant
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_mul (h g x v) (h t y v) (norm_nonneg _)
    ((norm_nonneg _).trans (h g x v))).trans_eq (by ring)

end CoefficientGram
end BMSZ.Analysis.Positive
