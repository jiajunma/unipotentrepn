import CombUnipotent.LocalData
import CombUnipotent.Theory.InductionWallSquare

/-! # Coordinates of a virtual Harish-Chandra character on a fixed infinitesimal block -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace CharacterSpace

variable {G M I : Type} [Group G] [Group M] {X : CharacterSpace G}

/-- Representatives of a block of irreducibles before any orbit cut. -/
structure Block (X : CharacterSpace G) (I : Type) where
  π : I → Action G
  member : ∀ i, π i ∈ X.cw
  simple : ∀ i, (π i).Simple
  separate : ∀ i j, ∀ u : (π i).V ≃L[ℂ] (π j).V,
    (π i).Intertwines (π j) u.toContinuousLinearMap → i = j

namespace Block
variable (b : Block X I)

def expand : (I →₀ ℂ) →ₗ[ℂ] (X.test →ₗ[ℂ] ℂ) :=
  Finsupp.linearCombination ℂ (X.trace ∘ b.π)

theorem single (i : I) (t : ℂ) :
    b.expand (Finsupp.single i t) = t • X.trace (b.π i) := by
  simp [expand]

theorem injective {D : LocalData}
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)] (hx : X ∈ D.characters G) :
    Function.Injective b.expand :=
  hCharacterIndependent.out X hx I b.π b.member b.simple b.separate

theorem uniqueness {D : LocalData}
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)] (hx : X ∈ D.characters G)
    {v w : I →₀ ℂ} (h : ∀ f, b.expand v f = b.expand w f) : v = w :=
  b.injective hx (LinearMap.ext h)

end Block

/-- Transfer distributions by the normalized constant term of the actual parabolic. -/
def Parabolic.transfer (p : Parabolic M G) :
    (p.source.test →ₗ[ℂ] ℂ) →ₗ[ℂ] (p.target.test →ₗ[ℂ] ℂ) where
  toFun θ := θ.comp p.constantTerm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Parabolic.transfer_trace {D : LocalData}
    [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)]
    {p : Parabolic M G} (hp : p ∈ D.traceModels M G)
    {V : Action M} {Y : Action G} (h : (V,Y) ∈ p.models) :
    p.transfer (p.source.trace V) = p.target.trace Y :=
  LinearMap.ext fun f ↦ (hNormalizedTrace.out p hp V Y h f).symm

end CharacterSpace

end BMSZ.Theory
