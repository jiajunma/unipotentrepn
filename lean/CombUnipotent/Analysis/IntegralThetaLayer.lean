import CombUnipotent.Analysis.IntegralThetaQuotient

/-! # Surjections from the lifts of the actual source layers -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module TensorProduct
open scoped Classical TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] {G H : Type*}
  {A M N : Type*} [AddCommGroup A] [Module R A] [Module S A] [SMulCommClass R S A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

variable {u : G → M →+ M} {I : Ideal R} {p : A ⊗[R] M →ₗ[S] N}
  {a : G → A → A}

/-- Preservation of powers uses semilinearity, not linearity over
the source coordinate ring. -/
def Preserves (u : G → M →+ M) (I : Ideal R) : Prop :=
  ∀ g r, r ∈ I → ∃ r' ∈ I, ∀ y, u g (r • y) = r' • u g y

namespace Preserves

variable (h : Preserves u I) (n : ℕ)

include h in
theorem powers (n : ℕ) : Stable u (power M I n) := by
  induction n with
  | zero => rw [power_zero]; exact fun _ _ _ ↦ trivial
  | succ k ih =>
    rw [power_succ]
    intro g y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro r hr x hx
      obtain ⟨r',hr',he⟩ := h g r hr
      rw [he]
      exact Submodule.smul_mem_smul hr' (ih g x hx)
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy

include h in
theorem multiple_stable : Stable (h.powers n).restrict (multiple (power M I n) I) :=
  fun g x hx ↦ (multiple_mem M I n _).mpr
    (h.powers (n+1) g _ ((multiple_mem M I n x).mp hx))

def action (h : Preserves u I) (n : ℕ) (g : G) : Layer M I n →+ Layer M I n :=
  (h.multiple_stable n).modulo g

theorem action_mk (g : G) (y : power M I n) :
    h.action n g ((multiple _ I).mkQ y) =
      (multiple _ I).mkQ ((h.powers n).restrict g y) := rfl

end Preserves

namespace ThetaQuotient
open Image

variable (w : ThetaQuotient a u p) (h : Preserves u I) (n : ℕ)

include w in
theorem graded_invariant (g : G) (x : A) (y : Layer M I n) :
    graded p I n (a g x ⊗ₜ[R] h.action n g y) = graded p I n (x ⊗ₜ[R] y) := by
  obtain ⟨z,rfl⟩ := (multiple _ I).mkQ_surjective y
  rw [Preserves.action_mk,graded_mk,graded_mk]
  apply congrArg (lower p I n).mkQ
  apply Subtype.ext
  exact w.invariant g x z.val

def project (w : ThetaQuotient a u p) (h : Preserves u I) (n : ℕ) :
    Theta R S a (h.action n) →ₗ[S] Piece p I n :=
  (diagonal R S a (h.action n)).liftQ (graded p I n) (diagonal_le (w.graded_invariant h n))

theorem project_mk (z : A ⊗[R] Layer M I n) :
    w.project h n ((diagonal R S a (h.action n)).mkQ z) = graded p I n z := rfl

theorem project_onto : Function.Surjective (w.project h n) := by
  intro y
  obtain ⟨z,rfl⟩ := graded_onto p I n y
  exact ⟨(diagonal R S a (h.action n)).mkQ z,rfl⟩

end ThetaQuotient

end BMSZ.Analysis.SectionTen.Moment
