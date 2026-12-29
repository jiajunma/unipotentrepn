import CombUnipotent.Homogeneous.VacuumDatum

/-! # Reversibility of the change of vacuum and independence of markings -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
  {O : OrbitRanks V xs} {b : Analysis.Kind} {η : G →* ℂ}
  {t : Cover G C} {x : Module.End ℂ V}
  [FiniteDimensional ℂ V]
  (h : s.rep = t.rep) (a : Correction s η) (d : Correction t η)

open Stabilizer Graded.Levi Orbit.MYD _root_.ILS

omit [FiniteDimensional ℂ V] in
theorem datum_action_injective :
    Function.Injective (Cycle.Datum.action (s := s) (x := x)) := by
  intro e f efg
  apply Cycle.Datum.ext
  apply MonoidHom.ext
  rintro ⟨g,hg,hx⟩
  obtain ⟨i,rfl⟩ := s.onto _ hg
  have eq := congrArg (s.vacuum i * ·) (congrFun efg i)
  dsimp only [Cycle.Datum.action] at eq
  rwa [unvacuum_at _ hx,unvacuum_at _ hx] at eq

theorem changeDatum_twice (e : Cycle.Datum s x) :
    changeDatum h.symm d a (changeDatum h a d e) = e := by
  apply datum_action_injective
  rw [changeDatum_action,changeDatum_action]

def vacuumEquiv (x : Module.End ℂ V) : Cycle.Datum s x ≃ Cycle.Datum t x where
  toFun := changeDatum h a d
  invFun := changeDatum h.symm d a
  left_inv := changeDatum_twice h a d
  right_inv := changeDatum_twice h.symm d a

theorem changeDatum_label (hb : Realizes C b) (hx : x ∈ C.p) (hn : IsNilpotent x)
    (e : Cycle.Datum s x) :
    Cycle.Datum.label hb hx hn d (changeDatum h a d e) = Cycle.Datum.label hb hx hn a e := by
  obtain ⟨E,⟨r⟩,hE,hT,hl⟩ := Cycle.Datum.spec hb hx hn a e
  rw [← hl]
  refine Cycle.Datum.independent hb hx hn d _ ?_ hE hT
  refine ⟨r.support,r.power,r.zero,?_,r.marked⟩
  intro i hi
  rw [changeDatum_action,← h]
  exact r.formula i (by rwa [h])

end BMSZ.Homogeneous
