import CombUnipotent.Analysis.ActualExtensionHaar

/-!
# Zero extension at unchanged rank and restriction of group coefficients

A split source with a negative coordinate causes a chamber issue
exactly for a nonzero second summand. The ambient coefficient can use
any signed representative with the correct absolute coordinates.
-/

noncomputable section
namespace BMSZ.Analysis.ActualExtension
open RootDensity Real MeasureTheory

variable {a b o : Signature}

theorem extend_same {n m : ℕ} (h : n = m) (t : Coord n) :
    ∀ i j, i < j → (|extend h.le t j| ≤ extend h.le t i
      ↔ |t (Fin.cast h.symm j)| ≤ t (Fin.cast h.symm i)) := by
  subst m
  intro i j _
  simp [extend]

theorem extend_chamber {hr : a.rank ≤ o.rank} {t : Coord a.rank} (ht : t ∈ a.chamber) :
    extend hr t ∈ o.chamber ↔ (∀ i, 0 ≤ t i) ∨
      (a.rank = o.rank ∧ o.kind = .D ∧ o.p = o.q) := by
  constructor
  · intro h
    by_cases hn : ∀ i, 0 ≤ t i
    · exact .inl hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    have he : a.rank = o.rank := hr.eq_or_lt.resolve_right (fun hl ↦ signed_obstruction hl i hi h)
    refine .inr ⟨he,(h.2 (Fin.cast he i)).resolve_left ?_⟩
    simpa [extend] using hi.not_ge
  · rintro (hn|⟨he,ho⟩)
    · have hh : unsigned t = t := funext (fun i ↦ abs_of_nonneg (hn i))
      simpa only [embed,hh] using embed_chamber hr ht
    · exact ⟨fun i j hij ↦ (extend_same he t i j hij).mpr (ht.1 _ _ hij),fun _ ↦ .inr ho⟩

theorem Ambient.extend_iff (h : Ambient a b o) {t : Coord a.rank} (ht : t ∈ a.chamber) :
    extend h.rank t ∈ o.chamber ↔ (∀ i, 0 ≤ t i) ∨ b.dim = 0 := by
  rw [extend_chamber ht]
  by_cases hn : ∀ i, 0 ≤ t i
  · simp [hn]
  rw [or_iff_right hn,or_iff_right hn]
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  obtain ⟨ha,hpq⟩ := (ht.2 i).resolve_left hi.not_ge
  have hl := h.left
  have hr := h.right
  have hv := o.valid
  constructor
  · rintro ⟨he,ho,h'⟩
    simp [Signature.rank,ha,ho] at he
    rw [Signature.dim]
    omega
  · rw [Signature.dim]
    intro hd
    have ho : o.kind = .D := by
      rcases h.kinds with ⟨ho,_⟩|⟨ho,_⟩
      · rcases ho with ho|ho
        · rw [ho] at hv
          simp [Valid] at hv
          omega
        · exact ho
      · exact ho.trans ha
    exact ⟨by simp [Signature.rank,ha,ho]; omega,ho,by omega⟩

/-- Replace the ambient weight by an upper bound invariant under sign changes. -/
theorem invariant_envelope {n : ℕ} {c d ν μ : ℝ} {Ξ V : Coord n → ℝ}
    (hc : 0 ≤ c) (H : HC (c / 2) d ν Ξ) (hv : IsBounded c μ Ξ V) :
    ∃ W : Coord n → ℝ, IsBounded c μ Ξ W ∧ ∀ t, V t ≤ W (unsigned t) := by
  obtain ⟨A,k,hA,h⟩ := (isBounded_iff hc H).mp hv
  let W := fun t : Coord n ↦ A * poly k t * exp (growth (c / 2) d ν μ t)
  exact ⟨W,(isBounded_iff hc H).mpr ⟨A,k,hA,fun _ ↦ le_rfl⟩,
    fun t ↦ by simpa [W,growth,rho,poly] using h t⟩

variable {G : Type*} [MeasurableSpace G] {dg : Measure G}
  {Ξ J U : Coord a.rank → ℝ} {Ξ' V : Coord o.rank → ℝ} {μ η : ℝ}
  {E F X Y : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {p : Seminorm ℂ E} {q : Seminorm ℂ X} {r : Seminorm ℂ F} {s : Seminorm ℂ Y}
  {A : G → Pairing E F} {B : G → Pairing X Y}

/-- Only the absolute values of the ambient Cartan coordinates are
prescribed. The ambient coefficient need not have any sign symmetry. -/
theorem lemma_7_3_signed (h : Ambient a b o)
    (T : Cartan dg J) (D : Density a.kind.alpha a.kind.beta (a.kind.nu a.dim) J)
    (H : HC a.kind.alpha a.kind.beta (a.kind.nu a.dim) Ξ)
    (H' : HC o.kind.alpha o.kind.beta (o.kind.nu o.dim) Ξ')
    (ht : Measurable T.coord) (hu : IsBounded a.kind.mult μ Ξ U)
    (hv : IsBounded o.kind.mult η Ξ' V) (hd : -(b.dim : ℝ) < μ + η)
    (R : G → Coord o.rank) (he : ∀ g, unsigned (R g) = embed h.rank (T.coord g))
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) (hs : Continuous s)
    (ha : CoeffBound A p r (U ∘ T.coord)) (hb : CoeffBound B q s (V ∘ R))
    (hm : ∀ x y u v, AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg) :
    ∃ C : ℝ, 0 ≤ C ∧ Nonempty
      (MatrixIntegral dg A B (tensorGauge hp hq) (tensorGauge hr hs) C) := by
  have hc : 0 ≤ o.kind.mult := by linarith [show 0 < o.kind.mult/2 from o.kind.alpha_pos]
  obtain ⟨W,hW,hw⟩ := invariant_envelope hc H' hv
  refine lemma_7_3 h T D H H' ht hu hW hd hp hq hr hs ha ?_ hm
  intro g x v
  change _ ≤ q x * s v * W (embed h.rank (T.coord g))
  rw [← he]
  exact (hb g x v).trans (mul_le_mul_of_nonneg_left (hw _)
    (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))

end BMSZ.Analysis.ActualExtension
