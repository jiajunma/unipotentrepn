import CombUnipotent.Analysis.IntegralFockExhaustion

/-! # Automatic compact multiplicities for the completion of the graded image -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V K Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  [Group K] {S : Submodule ℂ (K → ℂ)} {F : Layers V Y} {a : K → Module.End ℂ Y}
open QuotientDual MeasureTheory StarExact

variable {H : Type*} [Group H] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [PolynormableSpace ℂ Y] [T2Space Y]
  {i : K →* H} {t : H →* (Y →L[ℂ] Y)}
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] {dk : Measure K} [IsFiniteMeasure dk] [dk.IsMulRightInvariant]

variable [dk.IsInvInvariant] [FirstCountableTopology Y] [dk.IsOpenPosMeasure] [SecondCountableTopology K]
  {G : Type*} [Group G] [FiniteDimensional ℂ V] {Q : ClassicalSpace V}
  {s : Cover G Q} {τ : K → G} {xs : DualPart} {m : ℕ}
  {M : Type*} [AddCommGroup M] [Module (Poly V) M]
  {X : Type*} [AddCommGroup X] [Module ℂ X] {R : Layers V X}
  {g : K → Module.End ℂ X}

omit [FiniteDimensional ℂ V] in
theorem quotient_killed {L : Type*} [AddCommGroup L] [Module (Poly V) L]
    (f : M →ₗ[Poly V] L) (hf : Function.Surjective f)
    {I : Ideal (Poly V)} (hm : power M I m = ⊥) : power L I m = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.smul_le.mpr
  intro p hp y _
  obtain ⟨x,rfl⟩ := hf y
  rw [← map_smul,Submodule.mem_bot]
  have he : p • x ∈ (⊥ : Submodule (Poly V) M) :=
    hm.le (Submodule.smul_mem_smul hp Submodule.mem_top)
  rw [show p • x = 0 from he,map_zero]

include dk in
theorem multiplicity [IsNoetherian (Poly V) M]
    (hcpl : @CompleteSpace Y (IsTopologicalAddGroup.rightUniformSpace _))
    (hc : ∀ y, Continuous fun k ↦ t (i k) y)
    (hj : ∀ k ∈ Q.compactGroup, ∃ g, s.rep (τ g) = k)
    (hm : power M (Polarized.output Q xs) m = ⊥)
    (hp : ∀ n, FiniteDimensional ℂ (R.space n))
    (he : ∀ x, ∃ n, x ∈ R.space n)
    (hs : ∀ k n x, x ∈ R.space n → g k x ∈ R.space n)
    (f : M →ₗ[Poly V] R.Gr) (hf : Function.Surjective f)
    {u : G → M →+ M} (hu : ∀ k (p : Poly V) x, u k (p • x) = translates s p k • u k x)
    (heq : ∀ k x, f (u (τ k) x) = moved hs k (f x))
    (p : X →ₗ[ℂ] Y) (hd : DenseRange p)
    (hk : ∀ k x, p (g k x) = t (i k) (p x))
    (A : Coordinate V → Module.End ℂ Y) (hA : ∀ z x, p (R.act z x) = A z (p x)) :
    IrreducibleMultiplicity i t := by
  have h₀ : BaireSpace Y := baire_of_complete hcpl
  have ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ} := by
    let : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace _
    have : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
    apply accepts_compact
    intro x
    simpa only [Function.comp_def,map_inv] using (hc x).comp continuous_inv
  let F := R.image p A hA
  let q := (R.maps p A hA).induced
  have hq : Function.Surjective q := R.onto_image p A hA
  have hqf : Function.Surjective (q.comp f) := hq.comp hf
  have := isNoetherian_of_surjective _ (LinearMap.range_eq_top.mpr hqf)
  have hF (n) : FiniteDimensional ℂ (F.space n) := by
    change FiniteDimensional ℂ ((R.space n).map p)
    infer_instance
  have hD : Dense (Fock.alg F : Set Y) := by
    refine (show Dense (Set.range p) from hd).mono ?_
    rintro _ ⟨x,rfl⟩
    obtain ⟨n,hn⟩ := he x
    exact Fock.mem_alg.mpr ⟨n,x,hn,rfl⟩
  have hst (k : K) (n) (y) (h : y ∈ F.space n) : restrict i t k y ∈ F.space n := by
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨_,hs _ _ _ hx,hk _ _⟩
  have hl (k x) : moved hst k (q x) = q (moved hs k x) := by
    obtain ⟨w,rfl⟩ := R.lower.mkQ_surjective x
    apply congrArg F.lower.mkQ
    apply Subtype.ext
    exact funext fun n ↦ (hk k (w.val n)).symm
  have ht (k) (a : Poly V) (y) :
      moved hst k (a • y) = translates s a (τ k) • moved hst k y := by
    obtain ⟨x,rfl⟩ := hqf y
    rw [LinearMap.comp_apply,← map_smul,← map_smul,hl,hl,← heq,← heq,hu,map_smul,map_smul]
  exact (countable hc ha hF hst hD hj ht (quotient_killed _ hqf hm)).irreducible hcpl

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants
