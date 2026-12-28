import CombUnipotent.Theory.WavefrontGermEquation

/-! # One set of measures and local charts for all Levi parameters -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

/-- Geometric, Fourier and test data fixed before specifying either
character. The two degrees are related by the nilradical scaling. -/
structure Context (hp : Isotropic C P) (s : Kind) (ys : DualPart)
    (p : CharacterSpace.Parabolic L G) where
  ν : Measure (Vertical C P)
  [sfinite : SFinite ν]
  a : ℕ
  b : ℕ
  haar : Haar ν b
  fourier : Fourier hp ν
  source : Orbital hp.adapted.space ys
  target : Orbital C (induceComplex s (finrank ℂ P) ys)
  charts : LocalCharts hp ν source target
  A : Tests C p.source
  B : Tests C p.target
  coords : Coordinates hp ν p A B

attribute [instance] Context.sfinite

variable {p : CharacterSpace.Parabolic L G} {hp : Isotropic C P}
    (D : Context hp s ys p)

structure Source (π : Action L) (m : OrbitCycle hp.adapted.space ys) : Prop where
  regular : Regular p.source π (Function.support D.coords.J)
  expansion : Asymptotic D.A π D.a D.fourier.dY (middlePoint hp) D.source m

def Target (ρ : Action G) (n : OrbitCycle C (induceComplex s (finrank ℂ P) ys)) : Prop :=
  Asymptotic D.B ρ (D.a+D.b) D.fourier.dX id D.target n

variable {π : Action L} {ρ : Action G}
    {m : OrbitCycle hp.adapted.space ys} {n : OrbitCycle C (induceComplex s (finrank ℂ P) ys)}

theorem Context.induced (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hd : finrank ℂ (middle C P) = ys.sum) (hc : second ys ≤ finrank ℂ P)
    (h : p.Formula) (hpρ : (π,ρ) ∈ p.models) (ha : Source D π m) (hb : Target D ρ n) :
    n = hp.orbitMap s ys m :=
  orbit_equation D.coords D.haar D.fourier hs hk hd hc D.charts h hpρ
    ha.regular ha.expansion hb

end BMSZ.Theory.WavefrontRow.Incidence.Germs
