import CombUnipotent.AC.HCSymbols
import CombUnipotent.AC.BundleExact

/-! # The full additive comparison on any compatible good filtrations -/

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
  (e : Sequence M N R) {F : Layers V Y} (hF : Good F N.K)
  (ha : ∀ u, F.act u = N.D (direction Q u))

variable {xs : DualPart}
  {A : Layers V X} (hA : Good A M.K) (a : ∀ u, A.act u = M.D (direction Q u))
  {B : Layers V Z} (hB : Good B R.K) (b : ∀ u, B.act u = R.D (direction Q u))

include e ha a b

theorem rank_cycles (hp : ∃ n, power F.Gr (output Q xs) n = ⊥) :
    let C := Mixed.classes s xs
    (∃ n, power A.Gr (output Q xs) n = ⊥) ∧ (∃ n, power B.Gr (output Q xs) n = ⊥) ∧
      C.valid hA.graded ∧ C.valid hF.graded ∧ C.valid hB.graded ∧
      C.value hF.graded = C.value hA.graded + C.value hB.graded := by
  obtain ⟨hu,hv,hf,he⟩ := e.cycles hF ha hp
  have pu := ((Mixed.domain _ _ _).mp hu).2.1
  have pv := ((Mixed.domain _ _ _).mp hv).2.1
  obtain ⟨pa,_,ua,ea⟩ := Mixed.independent M (e.good_pull hF ha) hA (fun _ ↦ rfl) a pu
  obtain ⟨pb,_,vb,eb⟩ := Mixed.independent R (e.good_push hF ha) hB (fun _ ↦ rfl) b pv
  exact ⟨pa,pb,ua,hf,vb,he.trans (congrArg₂ (· + ·) ea eb)⟩

/-- Short exact sequences in JAMS §8.1, including mixed central action.
The bound uses the ideal of the actual orbit closure on the slice. -/
theorem exact_cycles (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty)
    (hp : ∃ n, power F.Gr (sliceIdeal Q xs) n = ⊥) :
    let C := Mixed.classes s xs
    (∃ n, power A.Gr (sliceIdeal Q xs) n = ⊥) ∧ (∃ n, power B.Gr (sliceIdeal Q xs) n = ⊥) ∧
      C.valid hA.graded ∧ C.valid hF.graded ∧ C.valid hB.graded ∧
      C.value hF.graded = C.value hA.graded + C.value hB.graded ∧
      Bundles.cycle hs xs hF.graded =
        Bundles.cycle hs xs hA.graded + Bundles.cycle hs xs hB.graded := by
  rw [slice_rank hx] at hp ⊢
  obtain ⟨pa,pb,ua,hf,vb,eq⟩ := rank_cycles e hF ha hA a hB b hp
  exact ⟨pa,pb,ua,hf,vb,eq,(congrArg (Bundles.extend hs xs) eq).trans (map_add _ _ _)⟩

end BMSZ.AC.HC
