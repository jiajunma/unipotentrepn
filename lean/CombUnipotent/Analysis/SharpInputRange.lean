import CombUnipotent.Analysis.SharpTests

/-!
# The full range of input exponents in the joint integral

Solving the joint inequalities for the input exponent gives an open ray, the empty
set or the entire line. The rank tests remove exactly the absent directions.

For the actual vacuum integral we quantify over all measurable scalar inputs with
the prescribed upper bound. The positive reference function belongs to this class
and detects the boundary. An individual coefficient can have faster decay.
-/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory ActualMargins
open scoped Classical

/-- Lower endpoint when the input group has positive rank. -/
def inputCutoff (S A : Signature) (E : ℝ) :=
  A.kind.nu A.dim - S.dim + if 0 < S.rank then loss S.kind.delta E else 0

theorem above_inputCutoff_iff (S A : Signature) (μ E : ℝ) :
    inputCutoff S A E < μ ↔
      0 < first S A μ ∧ (0 < S.rank → S.kind.delta < first S A μ + E) := by
  have eq : μ - (A.kind.nu A.dim - S.dim) = first S A μ := by unfold first; ring
  rw [inputCutoff, add_comm (A.kind.nu A.dim - S.dim), ← lt_sub_iff_add_lt, eq]
  by_cases hs : 0 < S.rank
  · rw [ite_eq_left hs, loss, max_lt_iff, sub_lt_iff_lt_add]
    simp [hs, and_comm]
  · simp [hs]

/-- Proposition 7.4 in terms of the input exponent, including both compact cases. -/
theorem margins_input_iff (S A : Signature) (μ E : ℝ) :
    Margins S A S.kind.alpha S.kind.beta (first S A μ) E ↔
      (0 < S.rank → 0 < E) ∧ (0 < A.rank → inputCutoff S A E < μ) := by
  constructor
  · intro h
    refine ⟨h.middle, fun ha ↦ (above_inputCutoff_iff S A μ E).mpr ⟨h.source ha, fun hs ↦ ?_⟩⟩
    have hd := h.diagonal hs ha
    rw [S.kind.beta_eq] at hd
    exact (mul_lt_mul_iff_right₀ S.kind.alpha_pos).mp hd
  · rintro ⟨he, hμ⟩
    have H (ha : 0 < A.rank) := (above_inputCutoff_iff S A μ E).mp (hμ ha)
    exact ⟨fun ha ↦ (H ha).1, he, fun hs ha ↦ S.kind.beta_eq.trans_lt
      (mul_lt_mul_of_pos_left ((H ha).2 hs) S.kind.alpha_pos)⟩

/-- A statement for independent checking, with the exponent and loss expanded. -/
def weightedRangeSpec (S A : Signature) (E : ℝ) (k l : ℕ) : Prop :=
  {μ : ℝ | Integrable (weighted S A S.kind.alpha S.kind.beta
    (μ + S.dim - A.kind.nu A.dim) E k l) (volume.prod volume)} =
    if 0 < S.rank ∧ E ≤ 0 then ∅
    else if 0 < A.rank then
      Set.Ioi (A.kind.nu A.dim - S.dim +
        if 0 < S.rank then max (S.kind.delta - E) 0 else 0)
    else Set.univ

/-- The admissible range is independent of both polynomial degrees. -/
theorem weighted_input_range (S A : Signature) (E : ℝ) (k l : ℕ) :
    {μ : ℝ | Integrable (weighted S A S.kind.alpha S.kind.beta (first S A μ) E k l)
      (volume.prod volume)} =
      if 0 < S.rank ∧ E ≤ 0 then ∅
      else if 0 < A.rank then Set.Ioi (inputCutoff S A E) else Set.univ := by
  ext μ
  rw [Set.mem_ofPred_eq, weighted_iff S A S.kind.alpha_pos S.kind.beta_pos.le, margins_input_iff]
  by_cases hs : 0 < S.rank
  · by_cases he : 0 < E
    · by_cases ha : 0 < A.rank <;> simp [hs, he, he.not_ge, ha]
    · simp [hs, he, le_of_not_gt he]
  · by_cases ha : 0 < A.rank <;> simp [hs, ha]

open SectionTen.InductionStep Symplectic Heisenberg

/-- The reference function itself realizes the growth exponent at every point. -/
theorem reference_input (A : ClassicalGroup) (μ : ℝ) :
    Upper A μ (fun g ↦ (reference A μ g : ℂ)) ∧
    Attains A μ (fun g ↦ (reference A μ g : ℂ)) ∧
    Measurable (fun g ↦ (reference A μ g : ℂ)) := by
  have eq (g : A.G) : ‖(reference A μ g : ℂ)‖ = reference A μ g := by
    rw [Complex.norm_real, reference, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨⟨1, 0, zero_le_one, fun g ↦ ?_⟩, ⟨1, 1, zero_lt_one, zero_le_one, fun g _ ↦ ?_⟩, ?_⟩
  · rw [eq]
    simp [poly]
  · rw [eq, one_mul]
  · have := A.continuous
    unfold reference growth rho mass moment
    fun_prop

/-- All scalar inputs in the growth class, for fixed oscillator and final factor. -/
def AllInputs {S A : ClassicalGroup} {l : ℕ} (B : Oscillator (S.G × A.G) l)
    (μ : ℝ) (q : S.G → ℂ) : Prop :=
  ∀ f : A.G → ℂ, Upper A μ f → Measurable f → Integrable (integrand B f q) (S.dg.prod A.dg)

/-- The quantified criterion with the two rates and the rank conditions written out. -/
def uniformInputSpec (S A : ClassicalGroup) (l : ℕ) (B : Oscillator (S.G × A.G) l)
    (μ W : ℝ) (q : S.G → ℂ) : Prop :=
  DualPair S.native.defining A.native.defining B → A.sig.kind = S.sig.kind.dual → Last S W q →
    ((∀ f : A.G → ℂ, Upper A μ f → Measurable f →
      Integrable (integrand B f q) (S.dg.prod A.dg)) ↔
      (0 < S.sig.rank → 0 < (A.sig.dim : ℝ) + W - 2 * S.sig.kind.nu S.sig.dim) ∧
      (0 < A.sig.rank → A.sig.kind.nu A.sig.dim - S.sig.dim +
        (if 0 < S.sig.rank then
          max (S.sig.kind.delta - (A.sig.dim + W - 2 * S.sig.kind.nu S.sig.dim)) 0
        else 0) < μ))

/-- The sharp uniform criterion requires no lower bound on each individual input. -/
theorem uniform_input_iff (S A : ClassicalGroup) (l : ℕ) (B : Oscillator (S.G × A.G) l)
    (μ W : ℝ) (q : S.G → ℂ) (P : DualPair S.native.defining A.native.defining B)
    (h : A.sig.kind = S.sig.kind.dual) (hq : Last S W q) :
    AllInputs B μ q ↔ (0 < S.sig.rank → 0 < last S.sig A.sig W) ∧
      (0 < A.sig.rank → inputCutoff S.sig A.sig (last S.sig A.sig W) < μ) := by
  rw [← margins_input_iff]
  constructor
  · intro hall
    obtain ⟨hu, hl, hm⟩ := reference_input A μ
    exact joint_necessary P h hl hq (hall _ hu hm)
  · exact fun hm _ hu hf ↦ joint_sufficient P h hu hf hq hm

variable {S A : ClassicalGroup} {l : ℕ} {B : Oscillator (S.G × A.G) l}
  {W μ : ℝ} {q : S.G → ℂ}

/-- At or below the endpoint, one explicit scalar input already fails absolute integrability. -/
theorem reference_obstruction (P : DualPair S.native.defining A.native.defining B)
    (h : A.sig.kind = S.sig.kind.dual) (hq : Last S W q) (ha : 0 < A.sig.rank)
    (hμ : μ ≤ inputCutoff S.sig A.sig (last S.sig A.sig W)) :
    ¬ Integrable (integrand B (fun g ↦ (reference A μ g : ℂ)) q) (S.dg.prod A.dg) := by
  intro hi
  have hm := joint_necessary P h (reference_input A μ).2.1 hq hi
  exact hμ.not_gt (((margins_input_iff _ _ _ _).mp hm).2 ha)

/-- In the split family, subtracting the extra decay from the final margin changes
the input endpoint precisely in types B and C*. -/
theorem split_cutoffs {s a u : Signature} {κ : ℕ} (e : Split s a u κ) (hs : 0 < s.rank) :
    inputCutoff s a (second s a u) = -(κ : ℝ) - 1 ∧
    inputCutoff s a (second s a u - s.kind.extra) =
      -(κ : ℝ) - (if s.kind = .B ∨ s.kind = .Cstar then 0 else 1) := by
  have hf := e.first_gap 0
  unfold first at hf
  simp only [inputCutoff, ite_eq_left hs, e.ambient_gap]
  constructor <;> cases h : s.kind <;> rw [h] at hf <;>
    norm_num [Kind.delta, Kind.mult, Kind.extra, loss, max_def] at hf ⊢ <;> linarith

/-- Both tests in the split case for arbitrary final factors at the indicated rates. -/
theorem uniform_split_iff {u : Signature} {κ : ℕ} {r : S.G → ℂ}
    (P : DualPair S.native.defining A.native.defining B) (e : Split S.sig A.sig u κ)
    (hs : 0 < S.sig.rank) (ha : 0 < A.sig.rank) (hq : Last S u.dim q)
    (hr : Last S ((u.dim : ℝ) - S.sig.kind.extra) r) :
    (AllInputs B μ q ↔ -(κ : ℝ) - 1 < μ) ∧
    (AllInputs B μ r ↔
      -(κ : ℝ) - (if S.sig.kind = .B ∨ S.sig.kind = .Cstar then 0 else 1) < μ) := by
  have eq : last S.sig A.sig u.dim = second S.sig A.sig u := rfl
  have eq' : last S.sig A.sig (u.dim - S.sig.kind.extra) =
      second S.sig A.sig u - S.sig.kind.extra := by unfold last second; ring
  have he : 0 < second S.sig A.sig u := by rw [e.ambient_gap]; split <;> norm_num
  have he' : 0 < second S.sig A.sig u - S.sig.kind.extra := by
    rw [e.ambient_gap]
    cases S.sig.kind <;> norm_num [Kind.extra]
  obtain ⟨hc, hc'⟩ := split_cutoffs e hs
  rw [uniform_input_iff _ _ _ _ _ _ _ P e.src hq, uniform_input_iff _ _ _ _ _ _ _ P e.src hr,
    eq, eq', hc, hc']
  simp [ha, he, he']

end BMSZ.Analysis.Sharp
