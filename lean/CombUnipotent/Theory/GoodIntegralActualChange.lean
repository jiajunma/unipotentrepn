import CombUnipotent.Theory.GoodIntegralActualGroups

/-! # The dependence of the fixed-history construction on the domain of transfer -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M)

variable {E : LocalData} (env : ∀ s z v, E.enveloping (b s z v).R)
  [LocalAssumptions D] [LocalAssumptions E] (r : M.Registered D) (u : LieModels b)
  (r' : M.Registered E)

def change : Catalog E M :=
  fun s z v ↦ {b s z v with registered := env s z v}

def changed : LieModels (change b env) :=
  fun s z v ↦ {u s z v with iso := (u s z v).iso}

/-- Changing the registry preserves the chosen history and all native factors. -/
theorem rebase_once (g : Groups b)
    (stages : ∀ {xs : DualPart} (p : Paint xs), b.stages.obj p ∈ E.globalizations)
    (charts : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim),
      ∃ (m : GoodOscillator.Row (M.tensors r.stable) (b.coordinates r g.pairs) p hd)
        (a : m.Scoped (u.model p) (u.model p.tail) (u.hc p.tail) E
          ((Catalog.category r g.smooth).continuous_neg (Catalog.components r g.smooth)))
        (k : _) (v : m.Z.family.Coordinates k),
        let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) a
        Compared q v ∧ Once q (nativeFactors q v)) :
    FixedData (change b env) r' (changed b env u) := by
  refine ⟨?g,stages,?_⟩
  case g =>
    refine ⟨?_,g.pairs,g.nonzero,g.constants⟩
    intro s z v
    obtain ⟨p,c,f,j,d,l,o⟩ := g.smooth s z v
    exact ⟨p,c,f,j,d,l,o⟩
  exact charts

theorem rebase (g : Groups b)
    (stages : ∀ {xs : DualPart} (p : Paint xs), b.stages.obj p ∈ E.globalizations)
    (charts : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim),
      ∃ (m : GoodOscillator.Row (M.tensors r.stable) (b.coordinates r g.pairs) p hd)
        (a : m.Scoped (u.model p) (u.model p.tail) (u.hc p.tail) E
          ((Catalog.category r g.smooth).continuous_neg (Catalog.components r g.smooth)))
        (k : _) (v : m.Z.family.Coordinates k),
        let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) a
        Compared q v ∧ InducedInputs q v) :
    FixedData (change b env) r' (changed b env u) := by
  refine FixedData.of_induced _ _ _ ?g stages ?_
  case g =>
    refine ⟨?_,g.pairs,g.nonzero,g.constants⟩
    intro s z v
    obtain ⟨p,c,f,j,d,l,o⟩ := g.smooth s z v
    exact ⟨p,c,f,j,d,l,o⟩
  exact charts

end BMSZ.Theory.GoodIntegral.Actual
