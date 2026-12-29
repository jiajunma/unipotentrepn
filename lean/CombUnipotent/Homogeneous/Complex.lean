import CombUnipotent.Homogeneous.Equivalence

/-! # Complex coefficients and the monoid of actual bundle classes -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}

open scoped TensorProduct

variable {P : Fibres α}

/-- JAMS §4 uses complex coefficients, with a monoid of actual classes. -/
abbrev Classes (P : Fibres α) := ℂ ⊗[ℤ] P.K

def actual (P : Fibres α) : Set (Classes P) :=
  {z | ∃ x ∈ P.effective, (1 : ℂ) ⊗ₜ[ℤ] x = z}

def complexRank (P : Fibres α) : Classes P →ₗ[ℂ] ℂ ⊗[ℤ] (α →₀ ℤ) :=
  P.weak.baseChange ℂ

theorem complexRank_bundle (i : P.ι) :
    complexRank P ((1 : ℂ) ⊗ₜ[ℤ] P.bundle i) =
      (1 : ℂ) ⊗ₜ[ℤ] Finsupp.single (P.base i) (finrank ℂ (P.fibre i) : ℤ) := by
  rw [complexRank,LinearMap.baseChange_tmul,P.weak_bundle]

variable (U r)

def complexEquiv : Classes (descent U r) ≃ₗ[ℂ] Classes (Stabilizer.bundles U r) :=
  LinearEquiv.baseChange ℤ ℂ _ _ (linearEquiv U r)

theorem complex_pure (a : ℂ) (x : (descent U r).K) :
    complexEquiv U r (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ] orderedEquiv U r x :=
  LinearEquiv.baseChange_tmul _ _ _ _ (e := linearEquiv U r) _ _

theorem actual_iff (x : Classes (descent U r)) :
    complexEquiv U r x ∈ actual (Stabilizer.bundles U r) ↔ x ∈ actual (descent U r) := by
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨z,rfl⟩ := (orderedEquiv U r).surjective y
    exact ⟨z,(effective_iff _ _ _).mp hy,
      (complexEquiv U r).injective ((complex_pure U r _ z).trans he)⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,(effective_iff U r y).mpr hy,(complex_pure U r _ _).symm⟩

theorem complex_weak (x : Classes (descent U r)) :
    complexRank (Stabilizer.bundles U r) (complexEquiv U r x) = complexRank (descent U r) x := by
  induction x using TensorProduct.inductionOn with
  | tmul a y => rw [complex_pure,complexRank,complexRank,LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul,weak]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add]

end BMSZ.Homogeneous
