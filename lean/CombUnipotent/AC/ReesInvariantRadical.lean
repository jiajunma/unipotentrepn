import CombUnipotent.AC.ReesHighDegree
import CombUnipotent.AC.ReesInvariantOperator
import CombUnipotent.AC.ReesSymbolPower
import CombUnipotent.AC.ReesHighPower
import CombUnipotent.AC.ReesUniformPower
import CombUnipotent.AC.LocalAction

/-! # Invariant functions of positive order lie in the radical of the annihilator
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Analysis.SectionTen.HarishChandra
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} {s : Cover G Q}
    {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M}
    (d : Compatible s v) (h : Mixed.OnSlice Q M)
variable [FiniteDimensional ℂ V] [IsNoetherian (Poly V) M]
    (hr : Rational s (compactOp d)) (ht : FiniteTypes (Affine.rep d))
    (hs : ∀ x : M, (∀ n, x ∈ power M (point (0 : End ℂ V)).asIdeal n) → x = 0)

include h hr ht hs in
theorem invariant_radical (p : Poly V) (hp : ev 0 p = 0)
    (hi : ∀ (g : V ≃ₗ[ℂ] V) y, ev (g.conj y) p = ev y p) :
    p ∈ (Module.annihilator (Poly V) M).radical := by
  let I := (point (0 : End ℂ V)).asIdeal
  let F : ℕ → Submodule ℂ M := fun n ↦ (power M I n).restrictScalars ℂ
  have hd : Antitone F := by
    intro n m hnm x hx
    exact (antitone_nat_of_succ_le (power_le M I) hnm) hx
  have he (n : ℕ) (x : M) : (multiply M p ^ n) x = p ^ n • x :=
    symbol_power p _ (fun x ↦ rfl) n x
  have hu := locally_nil (Affine.rep d) ht (fun x ↦ (Mixed.local_of_rational hr x).1)
    F hd hs (multiply M p) (invariant_commutes d h p hi) (by
      intro n x
      rw [he]
      exact high_power p hp n x)
  apply uniform_kill p
  intro x
  obtain ⟨n,hn⟩ := hu x
  exact ⟨n,(he n x).symm.trans hn⟩

end BMSZ.AC.Rees
