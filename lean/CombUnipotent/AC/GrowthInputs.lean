import CombUnipotent.AC.DimensionInputs

/-! # The two independent estimates for the PBW dimension bound -/

noncomputable section
namespace BMSZ.AC.Growth
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open BMSZ.Theory.MixedBound Symbols Fock

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}

variable [FiniteDimensional ℂ V]

def layerBound (Q : ClassicalSpace V) (F : Layers V X) : Prop :=
  ∃ C : ℕ, ∀ n, finrank ℂ (F.space n) ≤
    C * (n+1) ^ AV.DualSpace.dim (tracePoint Q '' support Q F.Gr)

def detects (M : HC s X) (F : Layers V X) (a b : ℕ) : Prop :=
  ∀ k : ℕ, ∀ u ∈ (pbw Q).V ^ k,
    (∀ y ∈ F.space (a*k+b), atVector M y u = 0) → u ∈ M.fibre.ann

/-- Issue 195. The support belongs to this very filtration. -/
def HilbertBound (s : Cover G Q) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X) (F : Layers V X),
    Good F M.K → (∀ u, F.act u = M.D (HC.direction Q u)) → layerBound Q F

/-- Issue 196. No choice of orbit or infinitesimal character. -/
def OperatorDetection (s : Cover G Q) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X) (F : Layers V X),
    Good F M.K → (∀ u, F.act u = M.D (HC.direction Q u)) → ∃ a b : ℕ, detects M F a b

end BMSZ.AC.Growth
