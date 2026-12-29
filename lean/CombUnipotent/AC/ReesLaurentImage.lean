import CombUnipotent.AC.ReesLaurentOffset
import CombUnipotent.AC.ReesLaurentInto
import CombUnipotent.AC.ReesLaurentFrom
import CombUnipotent.AC.LaurentSections

/-! # The image over the punctured axis equals the delayed Rees space
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical
open ClassicalSpace ClassicalSpace.PolarOrbit OrbitFibre.Regular
open Filtered

variable {V X G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [Group G] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {s : Cover G Q} (M : HC s X)
    (J : Submodule ℂ (ℤ → X)) (b : ℤ)
    (ht : ∀ z ∈ J, (fun i : ℤ ↦ z (i-1)) ∈ J)
    (hb : ∀ z ∈ J, ∀ i ≤ b, z i = 0)
    (hd : ∀ a : Q.g, ∀ z ∈ J, (fun i : ℤ ↦ M.D a (z (i-1))) ∈ J)
    (hex : ∀ x : X, ∃ i : ℤ, x ∈ laurentSpace J i)
    (hs : ∀ z ∈ J, (Function.support z).Finite)
    (hg : ∀ z ∈ J, ∀ i : ℤ, (fun n : ℤ ↦ if n = i then z i else 0) ∈ J)

include hs hg in
theorem laurent_image :
    J = ((Natural.levels (laurentLayers M J b ht hb hd)
      (laurent_exhaust M J b ht hb hd hex)).delay b).rees := by
  let F := (Natural.levels (laurentLayers M J b ht hb hd)
    (laurent_exhaust M J b ht hb hd hex)).delay b
  have hp (i : ℤ) (x : X) :
      x ∈ F.piece i ↔ (fun n : ℤ ↦ if n = i then x else 0) ∈ J := by
    change x ∈ (laurentLayers M J b ht hb hd).space (i-b).toNat ↔ _
    rw [laurent_offset]
    rfl
  exact le_antisymm (laurent_into F J hp hs hg) (laurent_from F J hp)

end BMSZ.AC.Rees
