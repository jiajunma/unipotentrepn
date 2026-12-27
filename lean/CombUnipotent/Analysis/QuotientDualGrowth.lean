import CombUnipotent.Analysis.QuotientDualCriterion
import CombUnipotent.Analysis.QuotientDualEndpoints
import CombUnipotent.Analysis.DoubleGrowth

/-! # Convergence of both orders with canonical smooth duals -/

noncomputable section
namespace BMSZ.Analysis
open Real MeasureTheory QuotientDual

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
variable {J Z : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup Z] [Module ℂ Z]
  [TopologicalSpace J] [TopologicalSpace Z]
  {A : G → Pairing E U} {B : H × G → Pairing F V} {C : H → Pairing J Z}

  {e : H} {i : G} {M : Move B e} {M' : Move (B ∘ Prod.swap) i}
  {n m r l : ℕ} {c ν ν' μ N N' N'' : ℝ}
  {Ξ W₀ : Coord n → ℝ} {Ξ' J' W : Coord m → ℝ} {Ξ₀ : Coord r → ℝ}
  {L K : Type*} [MeasurableSpace L] [TopologicalSpace K] [CompactSpace K]
  {O : L × H → Pairing (CompletedTensor F J) (CompletedTensor V Z)}
  {j : G → L} {t : L → Coord r}

attribute [local instance] CompletedTensor.polynormable

variable [Group H] [Group L] [IsTopologicalAddGroup F]
  [FirstCountableTopology (CompletedTensor U V)] [FirstCountableTopology (CompletedTensor V Z)]
  {Y₁ Y₂ : Type*} [AddCommGroup Y₁] [Module ℂ Y₁] [UniformSpace Y₁]
  [IsUniformAddGroup Y₁] [ContinuousSMul ℂ Y₁] [CompleteSpace Y₁] [FirstCountableTopology Y₁]
  [Module ℝ Y₁] [IsScalarTower ℝ ℂ Y₁] [LocallyConvexSpace ℝ Y₁]
  [AddCommGroup Y₂] [Module ℂ Y₂] [UniformSpace Y₂]
  [IsUniformAddGroup Y₂] [ContinuousSMul ℂ Y₂] [CompleteSpace Y₂] [FirstCountableTopology Y₂]
  [Module ℝ Y₂] [IsScalarTower ℝ ℂ Y₂] [LocallyConvexSpace ℝ Y₂]
  {ρ₁ : H →* (Y₁ →L[ℂ] Y₁)} {ρ₂ : L →* (Y₂ →L[ℂ] Y₂)}
  {μ₁ : Measure H} {μ₂ : Measure L} {test₁ : Set (H → ℂ)} {test₂ : Set (L → ℂ)}

omit [FirstCountableTopology (CompletedTensor U V)] [FirstCountableTopology (CompletedTensor V Z)]
  [IsUniformAddGroup Y₁] [ContinuousSMul ℂ Y₁] [CompleteSpace Y₁] [FirstCountableTopology Y₁]
  [Module ℝ Y₁] [IsScalarTower ℝ ℂ Y₁] [LocallyConvexSpace ℝ Y₁]
  [IsUniformAddGroup Y₂] [ContinuousSMul ℂ Y₂] [CompleteSpace Y₂] [FirstCountableTopology Y₂]
  [Module ℝ Y₂] [IsScalarTower ℝ ℂ Y₂] [LocallyConvexSpace ℝ Y₂] in
/-- The four tests in Proposition 7.4 on the spaces of Definition 6.5.
The first outside group is written in the coordinates of (7.2). -/
theorem Iterations.four_convergences_of_duals
    (X : Input c (c ^ 2) ν' μ Ξ' J' W)
    (Y : Density (c / 2) (c ^ 2) ν W₀) (Y' : HC (c / 2) (c ^ 2) ν Ξ)
    (Z₀ : HC (c / 2) (c ^ 2) (ν' + N'') Ξ₀)
    (T : Cartan dh W₀) (T' : Cartan dg J') (hw : Measurable W)
    (hd : 0 < μ + N - ν') (he : 0 < N' + N'' - 2 * ν)
    (hs : 2 * c < μ + N - ν' + (N' + N'' - 2 * ν))
    {P : Controlled A (W ∘ T'.coord)}
    {Q : Controlled B (fun z ↦ exp (joint (c / 2) (c ^ 2) N N'
      (T.coord z.1) (T'.coord z.2)))}
    {D : Controlled C (fun h ↦ exp (-(c / 2) * N'' * mass (T.coord h)))}
    (I : Iterations dh dg P Q D M M')
    (S : Controlled O (fun z ↦ exp (joint (c/2) (c^2) (N'+N'') N (t z.1) (T.coord z.2))))
    (ho : DirectSumModel O B C j) (R : Move O (j i)) (hR : R.Laws) (hM : M.Laws)
    {α α' α₀ : Type*} (d : RadialPolynomial.Geometry T.coord α)
    (d' : RadialPolynomial.Geometry T'.coord α') (d₀ : RadialPolynomial.Geometry t α₀)
    {a : G → E →L[ℂ] E} {b : Pairing E U} (hA : ∀ g x y, A g x y = b (a g x) y)
    {b₁ : Pairing (I.source.Left e) Y₁} {b₂ : Pairing (I.target.Left i) Y₂}
    (X₁ : ∃ e₁ : I.source.Right e ≃L[ℂ] Y₁,
      ∀ x y, b₁ x (e₁ y) = Pairing.reduce (I.source.form e) x y)
    (X₂ : ∃ e₂ : I.target.Right i ≃L[ℂ] Y₂,
      ∀ x y, b₂ x (e₂ y) = Pairing.reduce (I.target.form i) x y) :
    Convergent d' c ν' N Ξ' a b ∧
    Convergent d c ν N'' Ξ ((M.target hM).onQuotient (I.source.step e)) b₁ ∧
    Convergent d c ν (N'+N'') Ξ (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (LinearMap.mul ℂ ℂ) ∧
    ConvergentPair d' d₀ c N'' Ξ' Ξ₀ a b (I.ambient S ho hR).left b₂ := by
  obtain ⟨p,_⟩ := I.source_bound X Y' T' hw T.coord hd P Q
  obtain ⟨_,q,_⟩ := I.ambient_bound T Y Y' Z₀ X.hc he S ho R
  obtain ⟨h₁,h₂,h₃,h₄⟩ := double_criteria rfl rfl hd he hs
  have h : Bounded d' c μ Ξ' a b := by
    obtain ⟨u,_,hu,hwu,⟨Xu⟩⟩ := X.regularize
    refine ⟨u ∘ T'.coord,P.p,P.r,fun g ↦ hu _,
      (RadialPolynomial.definition_6_5 d' (fun r ↦ (X.H.pos r).le) _).mpr
        ⟨u,Xu.bounded,fun _ ↦ le_rfl⟩,P.hp,P.hr,fun g x y ↦ ?_⟩
    rw [← hA]
    exact (P.mono (u := u ∘ T'.coord) (fun _ ↦ hwu _)).bound g x y
  have h₀ : Bounded d c (-ν) Ξ (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (LinearMap.mul ℂ ℂ) := by
    refine ⟨fun _ ↦ 1,normSeminorm ℂ ℂ,normSeminorm ℂ ℂ,fun _ ↦ zero_lt_one,
      (RadialPolynomial.definition_6_5 d (fun r ↦ (Y'.pos r).le) _).mpr
        ⟨fun _ ↦ 1,trivial_bounded X.hc.le (sq_nonneg _) Y',fun _ ↦ le_rfl⟩,
      continuous_norm,continuous_norm,?_⟩
    exact Positive.Rallis.trivial_bound (G := H)
  obtain ⟨e₁,he₁⟩ := X₁
  obtain ⟨e₂,he₂⟩ := X₂
  exact ⟨⟨μ,h₁,h⟩,⟨_,h₂,
    of_reduced ⟨p⟩ (fun x ↦ (Y'.pos x).le)
      ((M.target hM).onQuotient_mk (I.source.step e)) e₁ he₁⟩,
    ⟨-ν,h₃,h₀⟩,⟨μ,_,h₄,h,
      of_reduced ⟨q⟩ (fun x ↦ (Z₀.pos x).le) (I.ambient S ho hR).left_mk e₂ he₂⟩⟩

theorem Iterations.four_convergences
    (X : Input c (c ^ 2) ν' μ Ξ' J' W)
    (Y : Density (c / 2) (c ^ 2) ν W₀) (Y' : HC (c / 2) (c ^ 2) ν Ξ)
    (Z₀ : HC (c / 2) (c ^ 2) (ν' + N'') Ξ₀)
    (T : Cartan dh W₀) (T' : Cartan dg J') (hw : Measurable W)
    (hd : 0 < μ + N - ν') (he : 0 < N' + N'' - 2 * ν)
    (hs : 2 * c < μ + N - ν' + (N' + N'' - 2 * ν))
    {P : Controlled A (W ∘ T'.coord)}
    {Q : Controlled B (fun z ↦ exp (joint (c / 2) (c ^ 2) N N'
      (T.coord z.1) (T'.coord z.2)))}
    {D : Controlled C (fun h ↦ exp (-(c / 2) * N'' * mass (T.coord h)))}
    (I : Iterations dh dg P Q D M M')
    (S : Controlled O (fun z ↦ exp (joint (c/2) (c^2) (N'+N'') N (t z.1) (T.coord z.2))))
    (ho : DirectSumModel O B C j) (R : Move O (j i)) (hR : R.Laws) (hM : M.Laws)
    {α α' α₀ : Type*} (d : RadialPolynomial.Geometry T.coord α)
    (d' : RadialPolynomial.Geometry T'.coord α') (d₀ : RadialPolynomial.Geometry t α₀)
    {a : G → E →L[ℂ] E} {b : Pairing E U} (hA : ∀ g x y, A g x y = b (a g x) y)
    {b₁ : Pairing (I.source.Left e) Y₁} {b₂ : Pairing (I.target.Left i) Y₂}
    (X₁ : CW ((M.target hM).onQuotient (I.source.step e))
      ((M.target hM).onRight (I.source.step e)) ρ₁ b₁ μ₁ test₁)
    (X₂ : CW (I.ambient S ho hR).left (I.ambient S ho hR).right ρ₂ b₂ μ₂ test₂) :
    Convergent d' c ν' N Ξ' a b ∧
    Convergent d c ν N'' Ξ ((M.target hM).onQuotient (I.source.step e)) b₁ ∧
    Convergent d c ν (N'+N'') Ξ (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (LinearMap.mul ℂ ℂ) ∧
    ConvergentPair d' d₀ c N'' Ξ' Ξ₀ a b (I.ambient S ho hR).left b₂ := by
  obtain ⟨e₁,he₁,_⟩ := X₁.identify (paired (M.target hM) (I.source.step e))
  obtain ⟨e₂,he₂,_⟩ := X₂.identify (I.ambient S ho hR).paired
  exact I.four_convergences_of_duals X Y Y' Z₀ T T' hw hd he hs S ho R hR hM d d' d₀ hA
    ⟨e₁,he₁⟩ ⟨e₂,he₂⟩

variable [TopologicalSpace H] [BorelSpace H] [SecondCountableTopology H] [SigmaFinite μ₁]
  [TopologicalSpace L] [BorelSpace L] [SecondCountableTopology L] [SigmaFinite μ₂]
  {K₁ K₂ : Type*}
  [Group K₁] [TopologicalSpace K₁] [CompactSpace K₁] [MeasurableSpace K₁]
  [BorelSpace K₁] [SecondCountableTopology K₁] {dk₁ : Measure K₁}
  [IsFiniteMeasure dk₁] [dk₁.IsOpenPosMeasure] {r₁ : H → ℝ} {i₁ : K₁ →* H}
  [Group K₂] [TopologicalSpace K₂] [CompactSpace K₂] [MeasurableSpace K₂]
  [BorelSpace K₂] [SecondCountableTopology K₂] {dk₂ : Measure K₂}
  [IsFiniteMeasure dk₂] [dk₂.IsOpenPosMeasure] {r₂ : L → ℝ} {i₂ : K₂ →* L}
  [PolynormableSpace ℂ Y₁] [PolynormableSpace ℂ Y₂]

omit [ContinuousSMul ℂ Y₁] [Module ℝ Y₁] [IsScalarTower ℝ ℂ Y₁] [LocallyConvexSpace ℝ Y₁]
  [ContinuousSMul ℂ Y₂] [Module ℝ Y₂] [IsScalarTower ℝ ℂ Y₂] [LocallyConvexSpace ℝ Y₂] in
theorem Iterations.four_convergences_generated
    (X : Input c (c ^ 2) ν' μ Ξ' J' W)
    (Y : Density (c / 2) (c ^ 2) ν W₀) (Y' : HC (c / 2) (c ^ 2) ν Ξ)
    (Z₀ : HC (c / 2) (c ^ 2) (ν' + N'') Ξ₀)
    (T : Cartan dh W₀) (T' : Cartan dg J') (hw : Measurable W)
    (hd : 0 < μ + N - ν') (he : 0 < N' + N'' - 2 * ν)
    (hs : 2 * c < μ + N - ν' + (N' + N'' - 2 * ν))
    {P : Controlled A (W ∘ T'.coord)}
    {Q : Controlled B (fun z ↦ exp (joint (c / 2) (c ^ 2) N N'
      (T.coord z.1) (T'.coord z.2)))}
    {D : Controlled C (fun h ↦ exp (-(c / 2) * N'' * mass (T.coord h)))}
    (I : Iterations dh dg P Q D M M')
    (S : Controlled O (fun z ↦ exp (joint (c/2) (c^2) (N'+N'') N (t z.1) (T.coord z.2))))
    (ho : DirectSumModel O B C j) (R : Move O (j i)) (hR : R.Laws) (hM : M.Laws)
    {α α' α₀ : Type*} (d : RadialPolynomial.Geometry T.coord α)
    (d' : RadialPolynomial.Geometry T'.coord α') (d₀ : RadialPolynomial.Geometry t α₀)
    {a : G → E →L[ℂ] E} {b : Pairing E U} (hA : ∀ g x y, A g x y = b (a g x) y)
    {b₁ : Pairing (I.source.Left e) Y₁} {b₂ : Pairing (I.target.Left i) Y₂}
    (X₁ : GeneratedCriterion μ₁ dk₁ r₁ i₁ ((M.target hM).onQuotient (I.source.step e))
      ((M.target hM).onRight (I.source.step e)) ρ₁ b₁)
    (X₂ : GeneratedCriterion μ₂ dk₂ r₂ i₂ (I.ambient S ho hR).left (I.ambient S ho hR).right ρ₂ b₂) :
    Convergent d' c ν' N Ξ' a b ∧
    Convergent d c ν N'' Ξ ((M.target hM).onQuotient (I.source.step e)) b₁ ∧
    Convergent d c ν (N'+N'') Ξ (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (LinearMap.mul ℂ ℂ) ∧
    ConvergentPair d' d₀ c N'' Ξ' Ξ₀ a b (I.ambient S ho hR).left b₂ := by
  obtain ⟨e₁,he₁,_⟩ := X₁.identify (paired (M.target hM) (I.source.step e))
  obtain ⟨e₂,he₂,_⟩ := X₂.identify (I.ambient S ho hR).paired
  exact I.four_convergences_of_duals X Y Y' Z₀ T T' hw hd he hs S ho R hR hM d d' d₀ hA
    ⟨e₁,he₁⟩ ⟨e₂,he₂⟩

end BMSZ.Analysis
