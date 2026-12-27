import CombUnipotent.Analysis.DefiningCartanContinuous

/-! # Intrinsic Cartan coordinates from the positive Gram operator -/

noncomputable section
namespace BMSZ.Analysis.Weights
open Real Finset

theorem moments_abs {m : ℕ} (c z : ℕ) (t : Coord m) :
    moments c z (fun i ↦ |t i|) = moments c z t := by
  funext k
  let f (x : ℝ) := exp (2 * x) ^ k
  have he (x : ℝ) : f |x| + f (-|x|) = f x + f (-x) := by
    rcases le_total x 0 with h|h
    · rw [abs_of_nonpos h,neg_neg,add_comm]
    · rw [abs_of_nonneg h]
  unfold moments
  rw [sum_axes c z _ f, sum_axes c z t f]
  simp only [he]

end BMSZ.Analysis.Weights
namespace BMSZ.ClassicalSpace
open Analysis

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {G : Type*} [Group G] [TopologicalSpace G]
  (M : C.MatrixModel G) {n : ℕ} {a : C.realGroup}

theorem polarGram_of_compact {k b : C.realGroup} (hk : k.val ∈ C.compactGroup)
    (hb : C.inverter * b * C.inverter⁻¹ = b⁻¹) :
    C.polarGram (k * b) = b * b := by
  have he : C.inverter * k = k * C.inverter :=
    Subtype.ext (LinearEquiv.ext hk.2)
  rw [mul_inv_eq_iff_eq_mul] at hb
  simp only [polarGram,mul_inv_rev, mul_assoc]
  rw [← mul_assoc C.inverter k, he]
  simp only [mul_assoc,inv_mul_cancel_left]
  rw [← mul_assoc b⁻¹ C.inverter, ← hb, mul_assoc, inv_mul_cancel_left]

namespace PositiveDiagonal
open Real

theorem gram_trace {g : C.realGroup} (D : PositiveDiagonal a n)
    (ha : a * a = C.polarGram g) (k : ℕ) :
    LinearMap.trace ℂ V ((C.polarGram g).val.toLinearMap ^ k) =
      ∑ i, ((D.d i : ℂ) * D.d i) ^ k := by
  have he (i) (m : ℕ) :
      ((C.polarGram g).val.toLinearMap ^ m) (D.b i) =
        ((D.d i : ℂ) * D.d i)^m • D.b i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearEquiv.coe_toLinearMap, ← ha]
      change _ • a.val (a.val (D.b i)) = _
      rw [D.eigen,map_smul,D.eigen,smul_smul,smul_smul,pow_succ]
      simp only [mul_assoc]
  rw [LinearMap.trace_eq_matrix_trace ℂ D.b,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [LinearMap.toMatrix_apply,he]

theorem gram_moments {g : C.realGroup} (D : PositiveDiagonal a n)
    (ha : a * a = C.polarGram g) {c z m : ℕ} {t : Analysis.Coord m}
    (s : Weights.Spectrum c z t D.d) (k : ℕ) :
    (LinearMap.trace ℂ V ((C.polarGram g).val.toLinearMap ^ k)).re =
      Weights.moments c z t k := by
  rw [D.gram_trace ha]
  have h (i) : ((D.d i : ℂ) * D.d i) ^ k =
      ((exp (2 * Weights.axis t (s.enum i)) ^ k : ℝ) : ℂ) := by
    rw [s.value, two_mul, exp_add, Complex.ofReal_pow, Complex.ofReal_mul]
  simp_rw [h]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact Equiv.sum_comp s.enum (fun i ↦ exp (2 * Weights.axis t i) ^ k)

end PositiveDiagonal

namespace MatrixModel
variable [FiniteDimensional ℂ V]
variable (R : RootDensity.Signature) (hf : R.Fits C)

/-- A spectrum of the positive square root of the Gram operator.
The predicate is independent of a choice of Cartan factorization. -/
def Singular (g : G) (t : Analysis.Coord R.rank) : Prop :=
  ∃ (a : C.realGroup) (D : PositiveDiagonal a (Module.finrank ℂ V)),
    a * a = C.polarGram (M.rep g) ∧
    Nonempty (Weights.Spectrum R.copies R.zeroWeights t D.d)

include hf in
theorem exists_ordered (g : G) :
    ∃ t, (Antitone t ∧ ∀ i, 0 ≤ t i) ∧ M.Singular R g t := by
  obtain ⟨k,b,hg,_,hi,hd,_⟩ := M.radial g
  obtain ⟨D⟩ := hd 1
  have hb : C.inverter * M.rep (b 1) * C.inverter⁻¹ = (M.rep (b 1))⁻¹ := by
    rw [← M.rep_L, ← map_inv, ← map_mul, ← map_mul, hi, map_inv]
  obtain ⟨t,ht,h₀,hs⟩ := D.ordered hb R hf
  refine ⟨t,⟨ht,h₀⟩,_,D,?_,hs⟩
  rw [hg,map_mul,polarGram_of_compact ((M.mem_compact k).mp k.property) hb]

/-- The ordered nonnegative tuple also in split orthogonal type. -/
def coord (hf : R.Fits C) (g : G) : Analysis.Coord R.rank :=
  (M.exists_ordered R hf g).choose

theorem coord_ordered (hf : R.Fits C) (g : G) :
    Antitone (M.coord R hf g) ∧ ∀ i, 0 ≤ M.coord R hf g i :=
  (M.exists_ordered R hf g).choose_spec.1

theorem coord_singular (hf : R.Fits C) (g : G) : M.Singular R g (M.coord R hf g) :=
  (M.exists_ordered R hf g).choose_spec.2

theorem coord_chamber (hf : R.Fits C) (g : G) : M.coord R hf g ∈ R.chamber := by
  obtain ⟨ht,h₀⟩ := M.coord_ordered R hf g
  exact ⟨fun i j h ↦ by rw [abs_of_nonneg (h₀ j)]; exact ht h.le, fun i ↦ Or.inl (h₀ i)⟩

variable {M R} {g : G} {t : Analysis.Coord R.rank}

omit [FiniteDimensional ℂ V] in
theorem Singular.moments (h : M.Singular R g t) (k : ℕ) :
    (LinearMap.trace ℂ V ((C.polarGram (M.rep g)).val.toLinearMap ^ k)).re =
      Weights.moments R.copies R.zeroWeights t k := by
  obtain ⟨a,D,ha,⟨s⟩⟩ := h
  exact D.gram_moments ha s k

theorem Singular.ordered_eq (h : M.Singular R g t) (ht : Antitone t)
    (hp : ∀ i, 0 ≤ t i) (hf : R.Fits C) : t = M.coord R hf g := by
  obtain ⟨hu,hq⟩ := M.coord_ordered R hf g
  refine Weights.moments_injective (c := R.copies) (z := R.zeroWeights)
    (by rcases R.copies_cases with h'|h' <;> omega) ht hu hp hq ?_
  funext k
  rw [← h.moments, ← (M.coord_singular R hf g).moments]

theorem Singular.chamber_eq_abs (h : M.Singular R g t) (ht : t ∈ R.chamber)
    (hf : R.Fits C) : (fun i ↦ |t i|) = M.coord R hf g := by
  obtain ⟨hu,hq⟩ := M.coord_ordered R hf g
  have ho : Antitone fun i ↦ |t i| := by
    intro i j hij
    rcases hij.eq_or_lt with rfl|hij
    · exact le_rfl
    · exact (ht.1 i j hij).trans (le_abs_self _)
  refine Weights.moments_injective (c := R.copies) (z := R.zeroWeights)
    (by rcases R.copies_cases with h'|h' <;> omega) ho hu (fun i ↦ abs_nonneg _) hq ?_
  rw [Weights.moments_abs]
  funext k
  rw [← h.moments, ← (M.coord_singular R hf g).moments]

end MatrixModel
end BMSZ.ClassicalSpace
