import CombUnipotent.Theory.WavefrontGermRestriction

/-! # Comparison of leading distributions from single-group character asymptotics -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

/-- Single-group leading term in exponential coordinates, with no
mention of normalized induction, centralizer indices or another cycle. -/
def Asymptotic {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {C' : ClassicalSpace U} {X : CharacterSpace G}
    (B : Tests C X) (ρ : Action G) (a : ℕ) (dX : Measure (Chart V))
    (j : Chart U → Chart V) (D : Orbital C' zs) (n : OrbitCycle C' zs) : Prop :=
  ∀ φ : SchwartzMap (Chart V) ℂ,
    Tendsto (value B ρ a φ) (𝓝[>] 0) (𝓝 (leading D n (fourier dX φ ∘ j)))

variable {p : CharacterSpace.Parabolic L G} {A : Tests C p.source} {B : Tests C p.target}
    {hp : Isotropic C P} {ν : Measure (Vertical C P)} {b : ℕ}
    {a : ℕ} {π : Action L} {ρ : Action G}
    {M : Orbital hp.adapted.space ys} {D : Orbital C (induceComplex s (finrank ℂ P) ys)}
    {m : OrbitCycle hp.adapted.space ys} {n : OrbitCycle C (induceComplex s (finrank ℂ P) ys)}
    (W : Coordinates hp ν p A B) (H : Haar ν b) (F : Fourier hp ν)

include H in
theorem comparison (h : p.Formula) (hpρ : (π,ρ) ∈ p.models)
    (hπ : Regular p.source π (Function.support W.J))
    (ha : Asymptotic A π a F.dY (middlePoint hp) M m)
    (hb : Asymptotic B ρ (a+b) F.dX id D n)
    (f : Chart V → ℝ) (hf : Probe f) :
    leading D n f = leading M m (descend hp ν f) := by
  obtain ⟨φ,ψ,he,hφ,hψ⟩ := F.descended hf
  have hz := tendsto_nhds_unique ((hb φ).sub (ha ψ)) (W.limit H he hπ h hpρ a)
  exact (leading_congr D n hφ).symm.trans
    ((sub_eq_zero.mp hz).trans (leading_congr M m hψ))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
