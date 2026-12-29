import CombUnipotent.Analysis.SharpInputRange

/-!
# The sharp test for both oscillator coefficients at any fixed target element

The input ranges over the whole measurable growth class. The oscillator vectors
range independently at every fixed target element. Translation on the second
oscillator transports the vacuum witness to that element.
-/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory ActualMargins
open SectionTen.InductionStep Symplectic Heisenberg
open scoped Classical

variable {S A U : ClassicalGroup} {l m : ℕ}
  {B : Oscillator (S.G × A.G) l} {C : Oscillator (U.G × S.G) m}
  {μ : ℝ} {f : A.G → ℂ}

/-- The integrand at a fixed element of the target group. -/
def coefficientProduct (B : Oscillator (S.G × A.G) l) (C : Oscillator (U.G × S.G) m)
    (t : U.G) (f : A.G → ℂ) (x y : Model l) (v w : Model m) (z : S.G × A.G) :=
  B.coeff z x y * f z.2 * C.coeff (t,z.1) v w

/-- Absolute integrability for every choice of the four oscillator vectors. -/
def AllVectors (B : Oscillator (S.G × A.G) l) (C : Oscillator (U.G × S.G) m)
    (t : U.G) (f : A.G → ℂ) : Prop :=
  ∀ (x y : Model l) (v w : Model m),
    Integrable (coefficientProduct B C t f x y v w) (S.dg.prod A.dg)

theorem coefficient_upper (P : DualPair S.native.defining A.native.defining B)
    (h : A.sig.kind = S.sig.kind.dual) (x y : Model l) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖B.coeff z x y‖ ≤ K * oscillator S A z := by
  obtain ⟨p,q,_,_,hb,_⟩ := P.estimate h
  refine ⟨p x * q y,mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _),fun z ↦ ?_⟩
  rw [← rate h]
  exact hb z x y

theorem translated_last_upper (Q : DualPair U.native.defining S.native.defining C)
    (hU : U.sig.kind = S.sig.kind.dual) (t : U.G) (v w : Model m) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ g, ‖C.coeff (t,g) v w‖ ≤ L * damping S U.sig.dim g := by
  have h' : S.sig.kind = U.sig.kind.dual := by
    rw [hU]
    cases S.sig.kind <;> rfl
  let w' := (C.atPoint (t,1)⁻¹).dual w
  obtain ⟨L,hL,he⟩ := coefficient_upper Q h' v w'
  refine ⟨L,hL,fun g ↦ ?_⟩
  have e : C.coeff (t,g) v w = C.coeff (1,g) v w' := by
    simpa [w'] using C.move_right (t,1) (1,g) v w
  rw [e]
  simpa only [last_rate hU,damping] using he (1,g)

/-- For each fixed target element one can choose vectors realizing a vacuum test. -/
theorem translated_vacuum (C : Oscillator (U.G × S.G) m) (t : U.G) :
    ∃ v w : Model m, ∀ g, C.coeff (t,g) v w = C.vacuum (1,g) := by
  let v := Vacuum.vector m
  refine ⟨v,(C.atPoint (t⁻¹,1)⁻¹).dual v,fun g ↦ ?_⟩
  simpa [v,Oscillator.vacuum] using (C.move_right (t⁻¹,1) (t,g) v v).symm

theorem AllVectors.vacuum {t : U.G} (hv : AllVectors B C t f) :
    Integrable (integrand B f (fun g ↦ C.vacuum (1,g))) (S.dg.prod A.dg) := by
  obtain ⟨v,w,he⟩ := translated_vacuum C t
  have e : coefficientProduct B C t f (Vacuum.vector l) (Vacuum.vector l) v w =
      integrand B f (fun g ↦ C.vacuum (1,g)) := by
    funext z
    rw [coefficientProduct,he]
    rfl
  rw [← e]
  exact hv _ _ _ _

theorem AllVectors.fubini {t : U.G} (hv : AllVectors B C t f) (x y : Model l) (v w : Model m) :
    ∫ g, ∫ a, coefficientProduct B C t f x y v w (g,a) ∂A.dg ∂S.dg =
      ∫ a, ∫ g, coefficientProduct B C t f x y v w (g,a) ∂S.dg ∂A.dg := by
  have := S.σfinite
  have := A.σfinite
  exact (integral_prod _ (hv x y v w)).symm.trans (integral_prod_symm _ (hv x y v w))

variable (P : DualPair S.native.defining A.native.defining B)
  (h : A.sig.kind = S.sig.kind.dual) (Q : DualPair U.native.defining S.native.defining C)
  (hU : U.sig.kind = S.sig.kind.dual)

/-- The criterion for a fixed scalar input, without any growth assumptions. -/
def vacuumVectorsSpec (S A U : ClassicalGroup) (l m : ℕ) (B : Oscillator (S.G × A.G) l)
    (C : Oscillator (U.G × S.G) m) (f : A.G → ℂ) : Prop :=
  DualPair S.native.defining A.native.defining B → A.sig.kind = S.sig.kind.dual →
  DualPair U.native.defining S.native.defining C → U.sig.kind = S.sig.kind.dual →
    ∀ t : U.G, Measurable f →
      ((∀ (x y : Model l) (v w : Model m),
        Integrable (fun z : S.G × A.G ↦ B.coeff z x y * f z.2 * C.coeff (t,z.1) v w)
          (S.dg.prod A.dg)) ↔
      Integrable (fun z : S.G × A.G ↦ B.vacuum z * f z.2 * C.vacuum (1,z.1))
        (S.dg.prod A.dg))

include P h Q hU in
/-- For any measurable input a single vacuum test controls all four vectors. -/
theorem all_vectors_vacuum_iff (t : U.G) (hf : Measurable f) :
    AllVectors B C t f ↔
      Integrable (integrand B f (fun g ↦ C.vacuum (1,g))) (S.dg.prod A.dg) := by
  refine ⟨fun hv ↦ hv.vacuum, ?_⟩
  intro hi x y v w
  obtain ⟨K,hK,hb⟩ := coefficient_upper P h x y
  obtain ⟨L,hL,hc⟩ := translated_last_upper Q hU t v w
  obtain ⟨_,_,h₀⟩ := vacuum_bound P h
  have hq : Measurable (fun z : S.G × A.G ↦ C.coeff (t,z.1) v w) :=
    ((C.coeff_continuous v w).comp (continuous_const.prodMk continuous_fst)).measurable
  have hy : Measurable (coefficientProduct B C t f x y v w) :=
    ((B.coeff_continuous x y).measurable.mul (hf.comp measurable_snd)).mul hq
  apply (hi.norm.const_mul (K*L)).mono' hy.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun z ↦ ?_
  simp only [coefficientProduct,integrand,norm_mul]
  have h₁ := (hb z).trans (mul_le_mul_of_nonneg_left (h₀ z).1 hK)
  have h₂ := (hc z.1).trans (mul_le_mul_of_nonneg_left ((Last.vacuum Q hU).lower z.1) hL)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (norm_nonneg (f z.2))) h₂
    (norm_nonneg _) (mul_nonneg (mul_nonneg hK (norm_nonneg _)) (norm_nonneg _))).trans_eq ?_
  ring

include P h Q hU in
theorem all_vectors_sufficient (t : U.G) (hu : Upper A μ f) (hf : Measurable f)
    (hm : Margins S.sig A.sig S.sig.kind.alpha S.sig.kind.beta
      (first S.sig A.sig μ) (second S.sig A.sig U.sig)) :
    AllVectors B C t f :=
  (all_vectors_vacuum_iff P h Q hU t hf).mpr
    (joint_sufficient P h hu hf (Last.vacuum Q hU) hm)

include P h Q hU in
theorem all_vectors_iff (t : U.G) (hu : Upper A μ f) (hl : Attains A μ f)
    (hf : Measurable f) :
    AllVectors B C t f ↔ Margins S.sig A.sig S.sig.kind.alpha S.sig.kind.beta
      (first S.sig A.sig μ) (second S.sig A.sig U.sig) :=
  (all_vectors_vacuum_iff P h Q hU t hf).trans (vacuum_iff P h Q hU hu hl hf)

open QuotientDual
variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

include P h Q hU in
/-- One source coefficient attaining the given order suffices for necessity. -/
theorem representation_vectors_iff (t : U.G)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hw : ∃ x y, Attains A μ (fun g ↦ J (π g x) y)) :
    (∀ x y, AllVectors B C t (fun g ↦ J (π g x) y)) ↔
      Margins S.sig A.sig S.sig.kind.alpha S.sig.kind.beta
        (first S.sig A.sig μ) (second S.sig A.sig U.sig) := by
  have hm (x : E) (y : V) : Measurable (fun g ↦ J (π g x) y) :=
    ((ClassicalGroup.pairing hb).comp ((hπ x).prodMk (continuous_const (y := y)))).measurable
  constructor
  · intro hv
    obtain ⟨x,y,hl⟩ := hw
    exact (all_vectors_iff P h Q hU t (upper_of_bounded hb x y) hl (hm x y)).mp (hv x y)
  · exact fun hg x y ↦ all_vectors_sufficient P h Q hU t (upper_of_bounded hb x y) (hm x y) hg

/-- Independent specification with the quantifiers, measures and both margins expanded. -/
def oscillatorRangeSpec (S A U : ClassicalGroup) (l m : ℕ) (B : Oscillator (S.G × A.G) l)
    (C : Oscillator (U.G × S.G) m) (t : U.G) (μ : ℝ) : Prop :=
  DualPair S.native.defining A.native.defining B → A.sig.kind = S.sig.kind.dual →
  DualPair U.native.defining S.native.defining C → U.sig.kind = S.sig.kind.dual →
    ((∀ f : A.G → ℂ, Upper A μ f → Measurable f →
        ∀ (x y : Model l) (v w : Model m),
          Integrable (fun z : S.G × A.G ↦ B.coeff z x y * f z.2 * C.coeff (t,z.1) v w)
            (S.dg.prod A.dg)) ↔
      (0 < S.sig.rank → 0 < (A.sig.dim : ℝ) + U.sig.dim - 2 * S.sig.kind.nu S.sig.dim) ∧
      (0 < A.sig.rank → 0 < μ + S.sig.dim - A.sig.kind.nu A.sig.dim ∧
        (0 < S.sig.rank → S.sig.kind.delta < (μ + S.sig.dim - A.sig.kind.nu A.sig.dim) +
          ((A.sig.dim : ℝ) + U.sig.dim - 2 * S.sig.kind.nu S.sig.dim))))

/-- Exact range for both oscillator coefficients throughout the measurable growth class. -/
theorem uniform_oscillator_iff (S A U : ClassicalGroup) (l m : ℕ) (B : Oscillator (S.G × A.G) l)
    (C : Oscillator (U.G × S.G) m) (t : U.G) (μ : ℝ)
    (P : DualPair S.native.defining A.native.defining B) (h : A.sig.kind = S.sig.kind.dual)
    (Q : DualPair U.native.defining S.native.defining C) (hU : U.sig.kind = S.sig.kind.dual) :
    (∀ f : A.G → ℂ, Upper A μ f → Measurable f → AllVectors B C t f) ↔
      (0 < S.sig.rank → 0 < second S.sig A.sig U.sig) ∧
      (0 < A.sig.rank → 0 < first S.sig A.sig μ ∧
        (0 < S.sig.rank → S.sig.kind.delta < first S.sig A.sig μ + second S.sig A.sig U.sig)) := by
  simp only [← above_inputCutoff_iff, ← margins_input_iff]
  constructor
  · intro hv
    obtain ⟨hu,hl,hf⟩ := reference_input A μ
    exact (all_vectors_iff P h Q hU t hu hl hf).mp (hv _ hu hf)
  · exact fun hm _ hu hf ↦ all_vectors_sufficient P h Q hU t hu hf hm

include P Q in
theorem split_oscillator_iff {κ : ℕ} (e : Split S.sig A.sig U.sig κ)
    (hs : 0 < S.sig.rank) (ha : 0 < A.sig.rank) (t : U.G) (μ : ℝ) :
    (∀ f : A.G → ℂ, Upper A μ f → Measurable f → AllVectors B C t f) ↔
      -(κ : ℝ) - 1 < μ := by
  rw [uniform_oscillator_iff _ _ _ _ _ _ _ _ _ P e.src Q e.tgt]
  have he : 0 < second S.sig A.sig U.sig := by rw [e.ambient_gap]; split <;> norm_num
  simp only [← above_inputCutoff_iff, (split_cutoffs e hs).1]
  simp [ha, he]

end BMSZ.Analysis.Sharp
