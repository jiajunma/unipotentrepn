import CombUnipotent.AC.ReesWeakReading
import CombUnipotent.AC.ReesRankCutoff
import CombUnipotent.AC.ReesRankZero
import CombUnipotent.AC.ReesRankWeak

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    {J : Type} [Fintype J] (M : J → Type)
    [∀ j, AddCommGroup (M j)] [∀ j, Module (Poly V) (M j)]
    [∀ j, Module ℂ (M j)] [∀ j, IsScalarTower ℂ (Poly V) (M j)]
    [∀ j, IsNoetherian (Poly V) (M j)]
    (O : OrbitRanks V xs)

/-- A finite product reads the sum of the component cycles. -/
theorem reads_product (w : J → SYD.Cycle) (h : ∀ j, O.reads (M j) (w j)) :
    O.reads (∀ j, M j) (∑ j, w j) := by
  obtain ⟨n, hpow, hweak⟩ := common_cutoff M O w h
  refine reads_of_value O (∀ j, M j) (power_product_zero M O.ideal hpow) ?_
  rw [weak_product M O n]
  exact Finset.sum_congr rfl (fun j _ => hweak j)

end BMSZ.AC.Rees
