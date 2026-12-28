import CombUnipotent.Theory.WavefrontGermCharacter

/-! # From normalized traces to the projected equality of Theorem A.3 -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

variable {p : CharacterSpace.Parabolic L G} {A : Tests C p.source} {B : Tests C p.target}
    {hp : Isotropic C P} {ν : Measure (Vertical C P)} {b : ℕ}
    {a : ℕ} {π : Action L} {ρ : Action G}
    {M : Orbital hp.adapted.space ys} {D : Orbital C (induceComplex s (finrank ℂ P) ys)}
    {m : OrbitCycle hp.adapted.space ys} {n : OrbitCycle C (induceComplex s (finrank ℂ P) ys)}
    (W : Coordinates hp ν p A B) (H : Haar ν b) (F : Fourier hp ν)

include H in
theorem orbit_equation [SFinite ν] (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hd : finrank ℂ (middle C P) = ys.sum) (hc : second ys ≤ finrank ℂ P)
    (hl : LocalCharts hp ν M D)
    (h : p.Formula) (hpρ : (π,ρ) ∈ p.models)
    (hπ : Regular p.source π (Function.support W.J))
    (ha : Asymptotic A π a F.dY (middlePoint hp) M m)
    (hb : Asymptotic B ρ (a+b) F.dX id D n) :
    n = hp.orbitMap s ys m :=
  coefficients hs hk hd hc hl m n (comparison W H F h hpρ hπ ha hb)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
