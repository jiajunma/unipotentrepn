import CombUnipotent.Cartans.RealParameterComparison

/-! # Support of a subquotient under the embedding of Proposition 4.10 -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Representation

variable {G I K T V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  {b : Basis I ℂ V} {c : Basis K ℂ W}

open JInduction
variable {N : Type} [Fintype N] [Finite G] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  (S : Resolution G N)

theorem Copies.occurs (D : Copies ρ τ) {n : N} (h : S.mult ρ n ≠ 0) : S.mult τ n ≠ 0 := by
  intro h₀
  have : Subsingleton ((S.action n).IntertwiningMap τ) := finrank_zero_iff.mp h₀
  apply h
  apply finrank_zero_iff.mpr
  constructor
  intro f g
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply D.separates
  intro e
  have he := Subsingleton.elim ((D.part e).comp f) ((D.part e).comp g)
  exact congrArg (fun u : (S.action n).IntertwiningMap τ ↦ u x) he

theorem quotient_occurs (p : ρ.IntertwiningMap τ) (hp : Function.Surjective p)
    {n : N} (h : S.mult τ n ≠ 0) : S.mult ρ n ≠ 0 := by
  intro h₀
  rw [Resolution.mult,Wreath.hom_symm] at h₀ h
  have : Subsingleton (ρ.IntertwiningMap (S.action n)) := finrank_zero_iff.mp h₀
  apply h
  apply finrank_zero_iff.mpr
  constructor
  intro f g
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := hp y
  have he := Subsingleton.elim (f.comp p) (g.comp p)
  exact congrArg (fun u : ρ.IntertwiningMap (S.action n) ↦ u x) he

theorem sub_occurs (p : ρ.IntertwiningMap τ) (hp : Function.Injective p)
    {n : N} (h : S.mult ρ n ≠ 0) : S.mult τ n ≠ 0 :=
  Copies.occurs S { E := Unit, part := fun _ ↦ p, separates := fun _ _ he ↦ hp (he ()) } h

variable {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  {δ : Representation ℂ G U}

structure Subquotient (ρ : Representation ℂ G V) (δ : Representation ℂ G U) where
  Z : Type
  [add : AddCommGroup Z]
  [mod : Module ℂ Z]
  [finite : FiniteDimensional ℂ Z]
  middle : Representation ℂ G Z
  inc : middle.IntertwiningMap ρ
  quot : middle.IntertwiningMap δ
  inj : Function.Injective inc
  onto : Function.Surjective quot

attribute [instance] Subquotient.add Subquotient.mod Subquotient.finite

theorem Subquotient.occurs (D : Subquotient ρ δ) {n : N} (h : S.mult δ n ≠ 0) :
    S.mult ρ n ≠ 0 :=
  sub_occurs S D.inc D.inj (quotient_occurs S D.quot D.onto h)

end BMSZ.Counting.Continuation.Wall
