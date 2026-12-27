import CombUnipotent.Cartans.RealParameterOccurrence

/-! # The reduction from (4.17) to the highest weight module -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Relation

variable {R G H J I K V W : Type} [Ring R] [Algebra ℂ R] [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {r : J → G} {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  {σ : Representation ℂ H W} {a : I → K} {b : Basis I ℂ V} {c : Basis K ℂ W}

open JInduction
open RealTorus.Coherent (Coset)
variable {L N Ω U : Type} [AddCommGroup L] [Fintype N] [PartialOrder Ω]
  [Finite G] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  {A : Coset G L} {δ : Representation ℂ G U}

namespace Comparison

variable (D : Comparison R A r ρ σ τ a b c) (S : Resolution G N)

/-- The real-group occurrence statement of (4.17), reduced to a single
highest weight basal span. -/
theorem to_highest {k : K} (C : Subquotient (D.real k) δ)
    {n : N} (h : S.mult δ n ≠ 0) : S.mult (highest σ τ c k) n ≠ 0 :=
  (D.prop_4_10 k).occurs S (C.occurs S h)

theorem first_bound {k : K} (C : Subquotient (D.real k) δ) (family : N → Ω)
    (label : N) (h : ∀ n, S.mult (highest σ τ c k) n ≠ 0 → family label ≤ family n)
    (n : N) (hn : S.mult δ n ≠ 0) : family label ≤ family n :=
  h n (D.to_highest S C hn)

end Comparison

end BMSZ.Counting.Continuation.Wall
