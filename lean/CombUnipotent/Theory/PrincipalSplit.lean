import CombUnipotent.Theory.PrincipalSeries
import CombUnipotent.Theory.SectionSplitData

/-! # The unique fine constituent at the ordered real Cartan parameter -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open UnitaryLift (ShortExact)
open Langlands (pull)
namespace CharacterSpace
variable {D : LocalData} [LocalAssumptions D] {T : Tower} {s : Kind} {z : Signs}
    {G : Type} [Group G] {A : CharacterSpace G} {I : Type} {b : A.Block I}
    {X Y : Action G} {f : G →* T.G s z} {u : Action (T.G s z)} {J : Set I} {a : T.A}
variable {xs : DualPart} {h : DualOrbit xs (root s)}
    {a : Bad.PAP (badDiagram h) s} {r : FineExterior.Family A}

namespace Principal
variable (p : Principal r b X)

omit [LocalAssumptions D] in
theorem exists_fine : ∃ i, p.carries i := by
  have hm := (r.formula p.principal p.finite).symm.trans p.one
  by_contra h
  have hz : p.total.sum (fun i m ↦ m * r.degree (b.π i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have : r.degree (b.π i) = 0 :=
      Nat.eq_zero_of_not_pos fun hd ↦ h ⟨i,hi,hd⟩
    simp [this]
  omega

omit [LocalAssumptions D] in
theorem unique_fine : ∃! i, p.carries i := by
  obtain ⟨i,hi⟩ := p.exists_fine
  exact ⟨i,hi,fun _ hj ↦ p.unique hj hi⟩

end Principal

/-- Data for the split input. The Vogan identification is to be
made on the full principal series, before the parabolic quotient. -/
structure SplitSeries (D : LocalData) (b : A.Block I) (r : FineExterior.Family A)
    (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s) (X : Action G) where
  T : Tower
  family : Kind
  signature : Signs
  map : G →* T.G family signature
  chart : b.Chart D map
  full : Action G
  inBlock : full ∈ chart.objects
  picture : FineExterior.Model full r
  stages : GLPrincipal.Stages h a full X

namespace SplitSeries
variable (d : SplitSeries D b r h a X)

def comparison : Principal r b X :=
  d.chart.compare d.inBlock d.picture d.stages.quotient

include d in
theorem quotient_series : ∃ w, A.Filtration b.π X w :=
  d.chart.image d.inBlock d.stages.quotient

def Vogan (M : SplitX s (nb xs s)) (view : I → M.target) : Prop :=
  ∀ w, A.Filtration b.π d.full w →
    ∀ i ∈ w.support, 0 < r.degree (b.π i) → view i = M.X (SplitX.parameter h a)

theorem fine {M : SplitX s (nb xs s)} {view : I → M.target} (hv : d.Vogan M view) :
    ∃ i, d.comparison.carries i ∧ view i = M.X (SplitX.parameter h a) := by
  obtain ⟨i,hi⟩ := d.comparison.exists_fine
  exact ⟨i,hi,hv _ d.comparison.principal i hi.1 hi.2⟩

end SplitSeries
end CharacterSpace

end BMSZ.Theory
