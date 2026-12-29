import CombUnipotent.AC.ReesLaurentOffset
import CombUnipotent.AC.ReesGoodRecurrence
import CombUnipotent.AC.TargetSymbols

/-! # Good filtration on the specified Harish-Chandra module from a Laurent lattice
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical
open ClassicalSpace ClassicalSpace.PolarOrbit OrbitFibre.Regular

variable {V X G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [Group G] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {s : Cover G Q} (M : HC s X)
    (J : Submodule ℂ (ℤ → X)) (b : ℤ)
    (ht : ∀ z ∈ J, (fun i : ℤ ↦ z (i-1)) ∈ J)
    (hb : ∀ z ∈ J, ∀ i ≤ b, z i = 0)
    (hd : ∀ a : Q.g, ∀ z ∈ J, (fun i : ℤ ↦ M.D a (z (i-1))) ∈ J)
    (hex : ∀ x : X, ∃ i : ℤ, x ∈ laurentSpace J i)
    (hk : ∀ g, ∀ z ∈ J, (fun i : ℤ ↦ M.K g (z i)) ∈ J)
    (hf : Module.Finite (Poly V) (laurentLayers M J b ht hb hd).Gr)

include hex hk hf in
theorem laurent_good : Good (laurentLayers M J b ht hb hd) M.K :=
  good_of_symbol M _ (fun _ ↦ rfl) hf (laurent_exhaust M J b ht hb hd hex)
    (laurent_stable M J b ht hb hd hk)

/-- The filtration uses the prescribed infinitesimal operators of M. -/
def laurentFiltration : HC.Filtration M :=
  ⟨laurentLayers M J b ht hb hd,laurent_good M J b ht hb hd hex hk hf,fun _ ↦ rfl⟩

end BMSZ.AC.Rees
