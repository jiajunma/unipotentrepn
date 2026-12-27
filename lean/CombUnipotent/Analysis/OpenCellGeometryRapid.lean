import CombUnipotent.Analysis.OpenCellGeometryTests

/-! # The rapid bound from KAK, moderate growth and scalar chart restrictions -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory

variable {G H Y E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H Y F W χ ρ}
  {P V Z X ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup P] [Module ℂ P] [TopologicalSpace P] [IsTopologicalAddGroup P]
  {A : G → V →L[ℝ] V} {q : P →L[ℂ] F}

/-- Polynomial growth of the vector representation in the matrix height. -/
def Moderate (A : G → V →L[ℝ] V) (ρ : G → E →L[ℂ] E) : Prop :=
  ∀ p : Seminorm ℂ E, Continuous p → ∃ (d : ℕ) (r : Seminorm ℂ E), Continuous r ∧
    ∀ g x, p (ρ g x) ≤ r x * height A g ^ d

variable [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ F] [MeasurableSpace G] {μ : Measure G}
  {n : ℕ} {J : Coord n → ℝ} {a b ν : ℝ} {T : Cartan μ J}

/-- No rapid estimate on vector-valued sections is assumed. -/
theorem rapid_of_geometry
    (he : Expands T A) (hm : Measurable (height A)) (D : Density a b ν J) (hb : 0 ≤ b)
    (hρ : Moderate A ρ) (hχ : ∀ g, ‖χ g‖ = 1)
    (hs : Function.Surjective q) (ho : IsOpenMap q)
    (B : ι → JetChart M A q X Z) (hB : WithSeminorms (fun i ↦ (B i).test)) :
    Nonempty (Rapid μ M.δ M.elementary) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*a*ν+1)
  refine ⟨⟨height A,height_pos _,n*k,he.volume hm D hb hk.le,?_⟩⟩
  intro r hr
  obtain ⟨s,c,_,hrc⟩ := Seminorm.bound_of_continuous hB r hr
  obtain ⟨u,hu,hu₁,hu₂⟩ := JetChart.scalar_decay B hs ho s
  let p := s.sup (fun i ↦ (B i).p)
  have hp : Continuous p := Seminorm.continuous_finsetSup (fun i _ ↦ (B i).hp)
  obtain ⟨d,r₀,hr₀,h⟩ := hρ p hp
  refine ⟨d,c • r₀,u,continuous_const.mul hr₀,fun g x f ↦ ?_,hu₂⟩
  have h₀ : 0 ≤ r₀ x * height A g ^ d :=
    mul_nonneg (apply_nonneg _ _) (pow_nonneg (height_pos _ _).le _)
  have h₁ := mul_nonneg h₀ (hu g f)
  refine (hrc _).trans ?_
  change (c:ℝ) * _ ≤ (c:ℝ) * r₀ x * _ * _
  rw [mul_assoc (c:ℝ),mul_assoc (c:ℝ)]
  apply mul_le_mul_of_nonneg_left _ c.val_nonneg
  apply Seminorm.finset_sup_apply_le h₁
  intro i hi
  apply (B i).test_le _ h₁
  intro y
  rw [(B i).matched.eval,map_smul_eq_mul,norm_mul,hχ,one_mul,mul_comm]
  have hi' : (B i).p ≤ p := Finset.le_sup (f := fun i ↦ (B i).p) hi
  exact mul_le_mul ((hi' _).trans (h g x)) (hu₁ i hi g y f) (norm_nonneg _) h₀

omit [MeasurableSpace G] in
theorem quadratic_unitary (χ : G →* ℂ) (h : ∀ g, χ g * χ g = 1) (g) : ‖χ g‖ = 1 := by
  have e := congrArg norm (h g)
  rw [norm_mul,norm_one] at e
  nlinarith [norm_nonneg (χ g)]

/-- The averaging operator is available on the full completed tensor model. -/
theorem extension_of_geometry
    [TopologicalSpace G] [OpensMeasurableSpace G] [SecondCountableTopology G]
    [T2Space W] [CompleteSpace W] [PolynormableSpace ℂ W]
    [TopologicalSpace.PseudoMetrizableSpace W] [UniformContinuousConstSMul ℂ W]
    (he : Expands T A) (hm : Measurable (height A)) (D : Density a b ν J) (hb : 0 ≤ b)
    (hρ : Moderate A ρ) (hχ : ∀ g, χ g * χ g = 1)
    (hs : Function.Surjective q) (ho : IsOpenMap q)
    (B : ι → JetChart M A q X Z) (hB : WithSeminorms (fun i ↦ (B i).test))
    (hc : ∀ w, Continuous (fun g ↦ M.δ g w)) :
    Nonempty (Extension μ M) := by
  obtain ⟨R⟩ := rapid_of_geometry he hm D hb hρ (quadratic_unitary _ hχ) hs ho B hB
  exact extension_of_rapid R hc

end BMSZ.Analysis.OpenCell.Induction
