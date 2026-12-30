import CombUnipotent.Analysis.IntegralCycleReflectionReading

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    {J : Type} [Fintype J] (M : J → Type)
    [∀ j, AddCommGroup (M j)] [∀ j, Module (Poly V) (M j)]
    [∀ j, Module ℂ (M j)] [∀ j, IsScalarTower ℂ (Poly V) (M j)]
    (O : OrbitRanks V xs)

/-- A finite family of readings can be computed at a single cutoff. -/
theorem common_cutoff (w : J → SYD.Cycle) (h : ∀ j, O.reads (M j) (w j)) :
    ∃ n : ℕ, (∀ j, power (M j) O.ideal n = ⊥) ∧ (∀ j, w j = O.weak (M j) n) := by
  classical
  have hex : ∀ j, ∃ n : ℕ, power (M j) O.ideal n = ⊥ ∧ w j = O.weak (M j) n := by
    intro j
    obtain ⟨n, hn, -, hw⟩ := h j
    exact ⟨n, hn, hw⟩
  choose r hr using hex
  let N : ℕ := Finset.univ.sup r
  have hrN : ∀ j, r j ≤ N := by
    intro j
    change r j ≤ Finset.univ.sup r
    exact Finset.le_sup (f := r) (Finset.mem_univ j)
  have hanti : ∀ j, Antitone (power (M j) O.ideal) := by
    intro j
    exact antitone_nat_of_succ_le (fun n => power_le (M := M j) (I := O.ideal) n)
  have hpow : ∀ j, power (M j) O.ideal N = ⊥ := by
    intro j
    apply le_antisymm
    · calc
        power (M j) O.ideal N ≤ power (M j) O.ideal (r j) := hanti j (hrN j)
        _ = ⊥ := (hr j).1
    · exact bot_le
  refine ⟨N, hpow, fun j => ?_⟩
  exact (hr j).2.trans
    (BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot.extend_weak O (hr j).1 (hrN j))

end BMSZ.AC.Rees
