import CombUnipotent.Theory.ParabolicScoped
import CombUnipotent.Analysis.IntegralInducedFamily

/-! # Use the scoped wavefront comparisons in the integral argument of Section 10 -/

noncomputable section

namespace BMSZ.Theory
open Module Orbit ClassicalSpace Analysis SYD Moment.Signed Cayley.KS
open scoped Classical

open Analysis.SectionTen

namespace CycleData
universe u
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {xs : DualPart} {s : Kind} (D : CycleData C xs)
  {G : Type*} {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

/-- Express that the class and the concrete action use the same definition
of the weak cycle at a bounded point. -/
def Presents (hs : RowType C s 0) (A : WeakAC.{u} G)
    (x : D.X) (t : G → X →L[ℂ] X) : Prop :=
  x ∈ D.bounded → A.has t (diagrams hs (D.weak x))

theorem Presents.iff {hs : RowType C s 0} {A : WeakAC.{u} G} {x : D.X}
    {t : G → X →L[ℂ] X} (h : D.Presents hs A x t) (hx : x ∈ D.bounded)
    (hsv : D.SchmidVilonen hs) (u : Cycle) :
    A.has t u ↔ RealClasses.encode (D.wf x) = u := by
  have ha := h hx
  rw [← D.compare hs hsv hx,diagrams_cycles] at ha
  exact ⟨fun hu ↦ A.equiv ha hu (ContinuousLinearEquiv.refl ℂ X) (fun _ _ ↦ rfl),
    fun he ↦ he ▸ ha⟩

end CycleData

namespace ParabolicModel
universe u v
variable {D : LocalData} [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] {J : ParabolicModel}
  {G H : Type*} {A : WeakAC.{u} G} {B : WeakAC.{v} H}
  {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {Y : Type v} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {t : G → X →L[ℂ] X} {r : H → Y →L[ℂ] Y} {e : J.Levi}

/-- Build the wavefront input of Lemma 10.6 from the two fields used in
Proposition 9.5. Both the supported classes and their indices are computed
by the real induction theorem. -/
def toWavefront (h : J ∈ D.parabolics)
    (hk : 0 < finrank ℂ J.P) (hc : second J.xs ≤ finrank ℂ J.P)
    (he : J.restriction e ∈ J.source.bounded)
    (ht : J.source.Presents (J.hp.adapted.row J.hs) A (J.restriction e) t)
    (hr : J.target.Presents J.hs B (J.normalized e) r) :
    WavefrontInduction J.hp J.s J.xs A B t r := by
  obtain ⟨sv,bar⟩ := comparisons h
  obtain ⟨hb,hw⟩ := bar e he
  refine {
    before := fun m ↦ m = J.source.wf (J.restriction e)
    after := fun n ↦ n = J.target.wf (J.normalized e)
    source_sv := fun u hu ↦ ⟨_,rfl,(ht.iff _ he sv.1 u).mp hu⟩
    transfer := ?_
    target_sv := by
      rintro _ rfl
      exact (hr.iff _ hb sv.2 _).mpr rfl }
  · rintro m rfl
    let a := fun z ↦ J.hp.orbitMap J.s J.xs (Finsupp.single z 1)
    have ha (z : RealClasses J.hp.adapted.space J.xs) :
        ∃ (N : Module.End ℂ (Isotropic.middle J.C J.P))
          (hn : RealElement J.hp.adapted.space N) (hnc : HasColumns N J.xs),
          RealClasses.ofMatrix hn hnc = z ∧ J.hp.GeometricCycle N (a z) := by
      induction z using Quotient.inductionOn with
      | _ z =>
        exact ⟨z.val,z.prop.1,z.prop.2,rfl,J.hp.geometric_basis J.hs hk hc z.prop.1 z.prop.2⟩
    refine ⟨a,fun z _ ↦ ha z,?_⟩
    exact (J.hp.geometric_eq_938 J.hs hk hc _ a (fun z _ ↦ ha z)).trans
      (hw _ ((J.hp.geometric_rule_iff J.hs hk hc).mpr rfl)).symm

end ParabolicModel

end BMSZ.Theory
