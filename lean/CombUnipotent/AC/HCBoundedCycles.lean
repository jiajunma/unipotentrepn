import CombUnipotent.AC.HCExactCycles
import CombUnipotent.AC.HCInheritance
import CombUnipotent.AC.Length

/-! # Exact cycles under the two-sided annihilator hypothesis -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Polarized Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}
variable [FiniteDimensional ℂ V]
  (e : Sequence M N R)
include e

open LocalAssumptions
variable {xs : DualPart}

/-- Use 8.2 on the middle term to start the graded calculation.
The two outer support statements then use the converse implication. -/
theorem Sequence.bounded_cycles [GradedSupport s xs]
    (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty)
    (hn : N.FiniteLength) (hp : N.bounded xs) :
    M.FiniteLength ∧ M.bounded xs ∧ R.FiniteLength ∧ R.bounded xs ∧
    ∀ {F : Layers V Y} (hF : Good F N.K), (∀ u, F.act u = N.D (direction Q u)) →
    ∀ {A : Layers V X} (hA : Good A M.K), (∀ u, A.act u = M.D (direction Q u)) →
    ∀ {B : Layers V Z} (hB : Good B R.K), (∀ u, B.act u = R.D (direction Q u)) →
    let C := Mixed.classes s xs
    C.valid hA.graded ∧ C.valid hF.graded ∧ C.valid hB.graded ∧
    C.value hF.graded = C.value hA.graded + C.value hB.graded ∧
    Bundles.cycle hs xs hF.graded =
      Bundles.cycle hs xs hA.graded + Bundles.cycle hs xs hB.graded := by
  obtain ⟨hm,hr⟩ := e.length hn
  have h := GradedSupport.compare (s := s) (xs := xs) hs hx
  obtain ⟨F,hF,ha⟩ := N.exists_good hn
  have hf := (h Y N hn F hF ha).mp hp
  have ht := exact_cycles e hF ha (e.good_pull hF ha) (fun _ ↦ rfl)
    (e.good_push hF ha) (fun _ ↦ rfl) hs hx hf
  refine ⟨hm,(h X M hm _ (e.good_pull hF ha) (fun _ ↦ rfl)).mpr ht.1,hr,
    (h Z R hr _ (e.good_push hF ha) (fun _ ↦ rfl)).mpr ht.2.1,?_⟩
  intro F hF a A hA b B hB c
  exact (exact_cycles e hF a hA b hB c hs hx ((h Y N hn F hF a).mp hp)).2.2

end BMSZ.AC.HC
