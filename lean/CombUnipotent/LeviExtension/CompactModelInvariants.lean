import CombUnipotent.LeviExtension.CompactModelExpansion

/-! # Compact Levi invariants in the tensor product with the finite vectors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}
  {S : Sections D X Y}

open FineExterior Analysis.OpenCell.Compact
open Analysis.StarExact.Decay

open scoped TensorProduct
variable {L : Type} [Group L] {i : L →* H}

/-- The smaller compact group maps into the compact Levi modulo
the kernel. Only the actions on the given coefficient space matter. -/
def OverlapAction (S : Sections D X Y) (i : L →* H) : Prop :=
  ∀ a, ∃ (p : Q) (k : K), (p : G) = k ∧ X.act (i a) = X.act (S.levi p)

theorem compact_value_finite (a : OverlapAction S i) (f : compactModule S) (k : K) :
    f.val k ∈ finiteSpace i (operators X) := by
  obtain ⟨U,hu,hU⟩ := compactCoefficients_value f.prop.1
  apply Submodule.finiteDimensional_of_le (S₂ := U)
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  obtain ⟨p,x,e,he⟩ := a l
  change X.act (i l) (f.val k) ∈ U
  rw [he,← f.prop.2 p x e]
  exact hU _

/-- Apply the section tensor in the original coefficient module. -/
def sectionTensor (K : Subgroup G) (X : Action H) (i : L →* H) :
    compactCoefficients K ℂ ⊗[ℂ] finiteSpace i (operators X) →ₗ[ℂ] (K → X.V) :=
  (LinearMap.pi fun k ↦ (finiteSpace i (operators X)).subtype.comp (LinearMap.proj k)).comp
    (compactTensor K (finiteSpace i (operators X)))

theorem sectionTensor_injective (K : Subgroup G) (X : Action H) (i : L →* H) :
    Function.Injective (sectionTensor K X i) := by
  intro x y h
  apply compactTensor_injective
  funext k
  exact Subtype.ext (congrFun h k)

/-- The fixed subspace for left translation combined with the Levi
action. Inversion gives the equivalent law for left induced sections. -/
def compactInvariants (S : Sections D X Y) (i : L →* H) :=
  (compactModule S).comap (sectionTensor K X i)

theorem compactInvariants_iff (t : compactCoefficients K ℂ ⊗[ℂ] finiteSpace i (operators X)) :
    t ∈ compactInvariants S i ↔
    ∀ (p : Q) (k : K), (p : G) = k → ∀ l : K,
      sectionTensor K X i t (k*l) = X.act (S.levi p) (sectionTensor K X i t l) := by
  refine ⟨fun h ↦ h.2,fun h ↦ ⟨?_,h⟩⟩
  exact compactCoefficients_map (compactTensor_mem t) (finiteSpace i (operators X)).subtypeL

def compactRealization (S : Sections D X Y) (i : L →* H) :
    compactInvariants S i →ₗ[ℂ] compactModule S :=
  ((sectionTensor K X i).comp (compactInvariants S i).subtype).codRestrict _
    fun t ↦ t.prop

theorem compactRealization_bijective (a : OverlapAction S i) :
    Function.Bijective (compactRealization S i) := by
  refine ⟨fun _ _ e ↦ Subtype.ext (sectionTensor_injective K X i (congrArg Subtype.val e)),?_⟩
  intro f
  obtain ⟨t,h⟩ := compactTensor_surjective
    (compactCoefficients_codRestrict f.prop.1 _ (compact_value_finite a f))
  have ht : sectionTensor K X i t = f.val := by
    funext k
    exact congrArg Subtype.val (congrFun h k)
  have hmem : t ∈ compactInvariants S i := by
    change sectionTensor K X i t ∈ compactModule S
    rw [ht]
    exact f.prop
  exact ⟨⟨t,hmem⟩,Subtype.ext ht⟩

end BMSZ.Theory.LeviExtension
