import CombUnipotent.Analysis.QuotientDualOrthogonal
import CombUnipotent.Analysis.QuotientDualCoinvariants

/-! # It suffices to test the multiplicities of single irreducible compact types -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open MeasureTheory

variable {K : Type*} [Group K] [TopologicalSpace K]
  {H : Type*} [Group H] {V : Type*}
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  (i : K →* H) (π : H →* (V →L[ℂ] V))

def IrreducibleMultiplicity : Prop :=
  ∀ S : Submodule ℂ (K → ℂ), FiniteDimensional ℂ S →
    (∀ f ∈ S, Continuous f) → Stable S → S ≠ ⊥ →
    (∀ T : Submodule ℂ (K → ℂ), T ≤ S → Stable T → T = ⊥ ∨ T = S) →
    FiniteDimensional ℂ (homSpace i π S)

omit [TopologicalSpace K] in
def restriction {S T : Submodule ℂ (K → ℂ)} (h : T ≤ S) :
    homSpace i π S →ₗ[ℂ] homSpace i π T where
  toFun A := ⟨A.val.comp (Submodule.inclusion h),fun t f g hf ↦
    A.property t (Submodule.inclusion h f) (Submodule.inclusion h g) hf⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [TopologicalSpace K] in
theorem finite_sup {S T R : Submodule ℂ (K → ℂ)}
    (ht : T ≤ S) (hr : R ≤ S) (he : T ⊔ R = S)
    [FiniteDimensional ℂ (homSpace i π T)] [FiniteDimensional ℂ (homSpace i π R)] :
    FiniteDimensional ℂ (homSpace i π S) := by
  refine FiniteDimensional.of_injective
    ((restriction i π ht).prod (restriction i π hr)) ?_
  intro A B h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  obtain ⟨y,hy,z,hz,hx⟩ := Submodule.mem_sup.mp (he.symm ▸ x.property : x.val ∈ T ⊔ R)
  have h₁ : A.val ⟨y,ht hy⟩ = B.val ⟨y,ht hy⟩ :=
    DFunLike.congr_fun (congrArg Subtype.val (congrArg Prod.fst h)) ⟨y,hy⟩
  have h₂ : A.val ⟨z,hr hz⟩ = B.val ⟨z,hr hz⟩ :=
    DFunLike.congr_fun (congrArg Subtype.val (congrArg Prod.snd h)) ⟨z,hz⟩
  have hx' : x = (⟨y,ht hy⟩ : S) + ⟨z,hr hz⟩ := Subtype.ext hx.symm
  rw [hx',map_add,map_add,h₁,h₂]

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]

include dk in
theorem finiteMultiplicity_iff : FiniteMultiplicity i π ↔ IrreducibleMultiplicity i π := by
  refine ⟨fun h S hf hc hs _ _ ↦ h S hf hc hs,fun h ↦ ?_⟩
  have aux (n : ℕ) : ∀ S : Submodule ℂ (K → ℂ), FiniteDimensional ℂ S →
      (∀ f ∈ S, Continuous f) → Stable S → Module.finrank ℂ S < n →
        FiniteDimensional ℂ (homSpace i π S) := by
    induction n with
    | zero => exact fun _ _ _ _ hn ↦ (Nat.not_lt_zero _ hn).elim
    | succ n ih =>
      intro S hf hc hs hn
      by_cases h₀ : S = ⊥
      · subst S
        have : Subsingleton (homSpace i π (⊥ : Submodule ℂ (K → ℂ))) := by
          constructor
          intro A B
          apply Subtype.ext
          apply LinearMap.ext
          intro x
          rw [Subsingleton.elim x 0,map_zero,map_zero]
        infer_instance
      by_cases h₁ : ∀ T : Submodule ℂ (K → ℂ), T ≤ S → Stable T → T = ⊥ ∨ T = S
      · exact h S hf hc hs h₀ h₁
      push Not at h₁
      obtain ⟨T,ht,hts,ht₀,ht'⟩ := h₁
      obtain ⟨R,hr,hrs,he⟩ := complement dk hc hs ht₀ ht hts
      have hT := ih T (Submodule.finiteDimensional_of_le ht) (fun _ hf ↦ hc _ (ht hf))
        hts (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne ht ht')) (Nat.le_of_lt_succ hn))
      have hR := ih R (Submodule.finiteDimensional_of_le hr.le) (fun _ hf ↦ hc _ (hr.le hf))
        hrs (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hr) (Nat.le_of_lt_succ hn))
      exact finite_sup i π ht hr.le he
  exact fun S hf hc hs ↦ aux _ S hf hc hs (Nat.lt_succ_self _)

variable [SecondCountableTopology K] [TopologicalSpace H] [ContinuousInv H]
  {U : Type*} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  {σ : H → U →L[ℂ] U} {B : Pairing V U}
  [FirstCountableTopology V] [PolynormableSpace ℂ V]

/-- The left admissibility input to the recognition theorem. -/
theorem admissible_of_irreducible (hi : Continuous i)
    (hp : ∀ x, Continuous fun g ↦ π g x) (b : Paired π σ B)
    (hv : @CompleteSpace V (IsTopologicalAddGroup.rightUniformSpace _))
    (hm : IrreducibleMultiplicity i π) : Admissible dk i π := by
  let : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup V := isUniformAddGroup_of_addCommGroup
  have hc (x) : Continuous fun k ↦ π (i k)⁻¹ x := (hp x).comp hi.inv
  exact finite_rank i π b ((finiteMultiplicity_iff i π dk).mpr hm) hc
    (accepts_compact (i := fun k ↦ (i k)⁻¹) hc)

end BMSZ.Analysis.QuotientDual
