import CombUnipotent.Analysis.IntegralThetaSmooth

/-! # The four fields of the one-step geometric bound from bounded graded modules -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open SectionTen SectionTen.Moment Module BMSZ.Orbit TensorProduct
open MeasureTheory Heisenberg QuotientDual _root_.ILS
open scoped Classical TensorProduct

universe u
variable {K L H G D D' V W : Type*} [Group K] [Group L] [Group H] [Group G] [Fintype D] [Fintype D']
  [TopologicalSpace G] [TopologicalSpace H] [MeasurableSpace H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {X Y ι : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [Fintype ι]
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  {F : Layers V X} {P : Paths V H D} {i : K →* H} {r : H →* (X →L[ℂ] X)}
  {B C : Type*} [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B]
  [AddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C]
  {a : K → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {b : TargetMove (Poly V) (Poly W) L a}
  {S : Set (Module.End ℂ V)} {T : Set (Module.End ℂ W)} {m : ℕ}
  {U : Associated.{u} (Poly V) K B} {Z : Associated.{u} (Poly W) L C}
  {θ : B →+ C} {xs : DualPart}

  {l : ℕ} {V' : Type*} [AddCommGroup V'] [Module ℂ V'] [TopologicalSpace V']
  (A : Oscillator (G × H) l) {dh : Measure H}
  {p : Seminorm ℂ (CompletedTensor X (Model l))}
  {q : Seminorm ℂ (CompletedTensor V' (Model l))}
  {c : ℝ} {Φ : H → Pairing X V'}
  (I : MatrixIntegral dh Φ (fun h ↦ A.coeff (1,h)) p q c)
  {j : L →* G} {P' : Paths W G D'} {v : C →+ MarkedCycle}
  [TopologicalSpace L] [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L]
  [CompactSpace L] {dk : Measure L} [IsFiniteMeasure dk] [dk.IsMulRightInvariant]
  [dk.IsOpenPosMeasure] [dk.IsInvInvariant]
  [SeparatingDual ℂ (CompletedTensor X (Model l) ⧸ Positive.Target.rel (⇑r) (Symplectic.source A))]
  [SeparatingDual ℂ (CompletedTensor X (Model l) ⧸ I.form.ker)]

theorem Geometry.of_regular {z : Three} {d : MarkedCycle}
    (α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))
    (hα : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β)
    (hβ : algebraMap (Poly W) (MvPolynomial ι ℂ) = pullback β α)
    (hreg : DualPart.RegularDescent xs (finrank ℂ V)) (hdim : xs.sum = finrank ℂ W)
    (hT : ∀ z, (α z).comp (β z) ∈ T)
    (hF : Layers.Good P i r F) (Y₀ : Layers W Y) (t : L → Y₀.Gr →+ Y₀.Gr)
    (f : Theta (Poly V) (Poly W) a hF.compact →ₗ[Poly W] Y₀.Gr)
    (hf : Function.Surjective f)
    (he : ∀ l z, f (b.action hF.compact l z) = t l (f z))
    (k : K → (V ≃ₗ[ℂ] V))
    (hk : ∀ l x, x ∈ S → (k l).conj x ∈ S)
    (hdiff : ∀ l u x, r (i l) (F.act u x) = F.act (conjugate (k l) u) (r (i l) x))
    (hu : U.valid hF.compact)
    (hm : power F.Gr (rankIdeal S (DualPart.momentDescent xs (finrank ℂ V))) m = ⊥)
    (ht : (∃ n, power Y₀.Gr (rankIdeal T xs) n = ⊥) → Z.valid t)
    (hr : Reduced U Z θ b (rankIdeal S (DualPart.momentDescent xs (finrank ℂ V))))
    (hp : Projects A I r)
    (R : Layers W (CompletedTensor X (Model l) ⧸ Positive.Target.rel (⇑r) (Symplectic.source A)))
    (hR : Layers.Good P' j (full A r) R)
    (q₀ : Y₀.Gr →ₗ[Poly W] R.Gr) (hq : Function.Surjective q₀)
    (hq' : ∀ l x, q₀ (t l x) = hR.compact l (q₀ x))
    (hs : ∀ x, Continuous fun k ↦ full A r (j k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (j k)⁻¹) (full A r) {κ | Continuous κ})
    (hv : Monotone v) (hd : v (θ (U.value hF.compact)) = d)
    (halg : v (Z.value t) = z.alg) (hfull : v (Z.value hR.compact) = z.full)
    (hint : ∀ M : Layers W (CompletedTensor X (Model l) ⧸ I.form.ker),
      ∀ hM : Layers.Good P' j ((Symplectic.target A).onQuotient I) M,
      Z.valid hM.compact → v (Z.value hM.compact) = z.integral) :
    Geometry A I r z d := by
  obtain ⟨hbound,hgeo⟩ := theorem_8_17_regular α β hα hβ hreg hdim hT
    hF Y₀ t f hf he k hk hdiff hu hm ht hr
  obtain ⟨hfull',hsm⟩ := Associated.of_surjection (ht hbound) q₀ hq hq'
  obtain ⟨q₁,h₁,_,_,e₁⟩ := hp
  obtain ⟨hne,hadd⟩ :=
    Associated.quotient_marked hR hfull' hv hs ha q₁ h₁.surjective e₁ hint
  rw [hfull] at hadd
  exact ⟨hne,fun _ _ _ _ ↦ hadd,by rw [← hfull,← halg]; exact hv hsm,
    by rw [← halg,← hd]; exact hv hgeo⟩

end BMSZ.Analysis.Symplectic
