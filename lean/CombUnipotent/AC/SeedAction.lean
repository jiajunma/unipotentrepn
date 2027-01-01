import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedMonoid
import CombUnipotent.AC.SeedRational
import CombUnipotent.AC.SeedMatrix

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- Construction of the scalar line as an algebraic pair. -/
theorem exists_action (a : Label s) :
    ∃ A : HC s ℂ, (∀ g, A.K g = scalar a g) ∧ A.D = 0 := by
  classical
  obtain ⟨k, hk⟩ := exists_scalar_action a
  refine ⟨{ K := k
            D := 0
            lie := by
              intro b c
              simp
            cov := by
              intro g b x
              simp
            reg := by
              have h : (fun g : G => k g) = scalar a := by
                funext g
                exact hk g
              have hreg : BMSZ.AC.Rational s (fun g : G => k g) := by
                rw [h]
                exact scalar_rational a
              exact hreg
            diff := by
              intro t
              refine ⟨fun _ => (1 : G), rfl, continuousAt_const, ?_, ?_⟩
              · intro u
                change HasDerivAt
                  (fun z : ℂ => u ((s.rep (1 : G)).toLinearMap)) (u t.val) 0
                have hu : u t.val = (0 : ℂ) := by
                  rw [matrix_zero t.val, map_zero]
                have hfun :
                    (fun z : ℂ => u ((s.rep (1 : G)).toLinearMap)) =
                      (fun _ : ℂ => (0 : ℂ)) := by
                  funext z
                  rw [matrix_zero ((s.rep (1 : G)).toLinearMap), map_zero]
                rw [hu, hfun]
                exact hasDerivAt_const _ _
              · intro x f
                have h0 :
                    HasDerivAt (fun _ : ℂ => f (k (1 : G) x)) (0 : ℂ) (0 : ℂ) :=
                  hasDerivAt_const _ _
                convert h0 using 1 <;> simp },
           ?_, ?_⟩
  · exact hk
  · rfl

end BMSZ.AC.PacketDescent.Seed
