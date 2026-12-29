import CombUnipotent.AC.Length

/-! # Nilpotent symbols on the source and the full algebraic lift -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

namespace HC

/-- Issue 235. All good filtrations of arbitrary finite-length modules. -/
def NilpotentSymbols (s : Cover G Q) : Prop :=
  ClassicalCover s → ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X),
    M.FiniteLength → ∀ (F : Layers V X), Good F M.K → (∀ u, F.act u = M.D (direction Q u)) →
      ∀ y ∈ Symbols.support Q F.Gr, IsNilpotent y

end HC

namespace Model

/-- Issue 236. The same image spaces as in the weighted comparison. -/
def NilpotentTransfer : Prop :=
  Sheet s → ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X)
    (F : Layers V X), Good F M.K → (∀ u, F.act u = M.D (HC.direction Q u)) →
    (∀ y ∈ Symbols.support Q F.Gr, IsNilpotent y) →
    ∃ T : Layers W (Z.Full M), Good T (Z.K M) ∧ (∀ v, T.act v = Z.D M (HC.direction P v)) ∧
      T.space = level F (Z.q M) ∧ ∀ y ∈ Symbols.support P T.Gr, IsNilpotent y

end Model

end BMSZ.AC
