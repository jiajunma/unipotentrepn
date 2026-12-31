import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.AlgebraicHead
import CombUnipotent.Howe.PositiveSimple
import CombUnipotent.Howe.PositiveNontrivial

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

variable (Z : Model s t α β b) {M : HC s X} {T : HC t (Z.Full M)}
open PositiveQuotient Analysis.Polar.Lie Analysis.RootDensity Analysis.SectionTen.HarishChandra
open scoped ComplexConjugate

/-- Simplicity of the nonzero admissible positive quotient of the full algebraic lift in JAMS 10.9. -/
theorem irreducible_positive_quotient [Nontrivial Y]
    (h : Z.AlgebraicHowe) (hs : Sheet s) (ht : Sheet t)
    (hm : M.Irreducible) (hr : Z.Realizes M T)
    (N : HC t Y) (p : Z.Full M →ₗ[ℂ] Y) (hp : Function.Surjective p)
    (hi : HC.Respects T N p) (hf : FiniteTypes N.K)
    (C : Analysis.Positive.Form Y) (he : ∀ x y, conj (C y x) = C x y)
    (hc : ∀ x, x ≠ 0 → 0 < (C x x).re)
    (hk : ∀ k : t.realCompact, ∀ x y, C (N.K k.val x) (N.K k.val y) = C x y)
    (hl : ∀ a : real P, ∀ x y, C (N.D (realInclusion P a) x) y + C x (N.D (realInclusion P a) y) = 0) :
    N.Irreducible := by
  rcases Z.algebraic_head_of_howe h hs hm hr with hsub | ⟨U, ⟨hU, -, hdom⟩, -⟩
  · exact (source_nontrivial hp hsub).elim
  · exact simple_positive_quotient ht hf U hU hdom hp hi C he hc hk hl

end BMSZ.AC.Model
