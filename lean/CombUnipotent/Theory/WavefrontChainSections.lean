import CombUnipotent.Theory.WavefrontChainUnique

/-! # A single source comparison for every aligned realization -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open scoped InnerProductSpace
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodDifferential GoodParabolic

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}
  (m : GoodParabolic.Base D W b c p hd) (P : m.Z.family.SiegelFactors)

variable {X Y : Smooth (L.obj p.tail)}

/-- One choice per Siegel character, using a single aligned source. -/
def Agreement (X : Smooth (L.obj p.tail)) : Prop :=
  ∀ j, RepresentativeSign m.Z P.chart D X (P.ψ j)

/-- The analytic sections needed on one specific source. -/
def ChartsAt (X : Smooth (L.obj p.tail)) : Prop :=
  ∀ j, ∃ L₀ Y, Analytic m.Z X P.chart (P.ψ j) L₀ Y

theorem Agreement.via (r : Agreement m P X) (q : Equivalent X Y) : Agreement m P Y := by
  obtain ⟨e,he⟩ := q
  intro j
  obtain ⟨S,T,a,ha,w,δ,f,hf⟩ := r j
  refine ⟨S,T,a,ha,w,δ,f.trans e,fun g x ↦ ?_⟩
  rw [ContinuousLinearEquiv.trans_apply,hf,map_smul,he]
  rfl

theorem Agreement.aligned (r : Agreement m P X) (a : Covers L)
    (hx : Prefix W C L p.tail X) (hy : Prefix W C L p.tail Y) : Agreement m P Y :=
  r.via m P (Prefix.unique b a hx hy)

theorem agreement_of_sections (hx : Series p.tail X)
    (h : ∀ j, ∃ L₀ Y, Section D m.Z X P.chart (P.ψ j) L₀ Y) : Agreement m P X := by
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  intro j
  obtain ⟨L₀,Y,z⟩ := h j
  obtain ⟨v,hv⟩ := pair z
  have r := hx.theorem_10_9.1
  obtain ⟨s⟩ := (analytic z).vector Q.setup Q.member r (GoodGrowth.series hx) (P.natural j)
  exact (Representative.of_model r v hv s).sign

theorem ChartsAt.geometries [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
    [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (g : ChartsAt m P X)
    (r : Agreement m P X) (hx : Series p.tail X) :
    GoodIntegral.Directional.Geometries m.Z P X := by
  intro j
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  obtain ⟨L₀,Y,z⟩ := g j
  obtain ⟨s⟩ := z.vector Q.setup Q.member hx.theorem_10_9.1 (GoodGrowth.series hx) (P.natural j)
  exact ⟨L₀,Y,with_pair Q.setup z ((r j).represented s)⟩

end BMSZ.Theory.WavefrontRow
