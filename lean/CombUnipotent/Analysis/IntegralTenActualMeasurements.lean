import CombUnipotent.Analysis.IntegralTenRealForms

/-! # The two cycle readings on the same pair of integrals at every test -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical ComplexConjugate
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology
open BMSZ.Analysis.Positive RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial Symplectic.Two ActualMargins Heisenberg.TensorIdentification
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

namespace ClassicalGroup.Family
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {v : MarkedCycle}
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]

variable (F : Family A U R s xs q)

/-- Both triples must be read on the very same iterated integral.
The second input is the quotient by the first integral's radical. -/
def Measurements (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (μ : ℝ)
    (v : MarkedCycle) (a b : Signs × Bool → Three) : Prop :=
  ∀ k, (F.d k).Cycles (F.γ k) (F.C k) F.D π J μ (a k.val) (b k.val)
    (formula s xs q k.val.1 (SectionTen.source v k.val.2)) (secondMap s xs q k.val.1)

omit [IsTopologicalAddGroup V] [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem Measurements.first {F : Family A U R s xs q} {a b : Signs × Bool → Three}
    (p : F.Measurements π J μ v a b) (k : Cases s xs) :
    (F.entry k).Realized π J (a k.val) := by
  obtain ⟨Z,h,_⟩ := p k
  exact ⟨_,_,_,Z.I.source.step 1,h.full,h.integral⟩

theorem measure_case (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (geo : F.UpperBounds π J μ v)
    (k : Cases s xs) :
    ∃ a b, (F.d k).Cycles (F.γ k) (F.C k) F.D π J μ a b
      (formula s xs q k.val.1 (SectionTen.source v k.val.2)) (secondMap s xs q k.val.1) ∧
    ∃ T : Tested A.dg R.dk R.native.K.subtype F.j F.ι F.W (coefficients π J) (F.action k)
        a b (formula s xs q k.val.1 (SectionTen.source v k.val.2))
        (secondMap s xs q k.val.1 a.integral),
      Moderate (RadialGrowth.weight U.native.coord) T.out := by
  have he : ∀ g, (F.γ k).val g = (F.χ k).val ((F.d k).j g) := by
    rw [F.left k]
    exact F.twist k
  have hι : Continuous (F.d k).ι := (F.right k).symm ▸ F.cont
  have hf : Forgets F.D F.W ((F.χ k).val.comp (F.d k).ι) := by
    rw [F.right k]
    exact F.forgets k
  obtain ⟨a,b,measure,test⟩ := (F.d k).read (F.χ k) (F.γ k) (F.phase k)
    (F.split h hv k) hπ hb hμ he (F.simple k) hι hf (geo k)
  rw [F.left k,F.right k] at test
  exact ⟨a,b,measure,test⟩

private def totalize (a : Cases s xs → Three) (i : Signs × Bool) : Three :=
  if hi : i ∈ tests s xs.sum then a ⟨i,hi⟩ else ⟨0,0,0⟩

private theorem at_index (a : Cases s xs → Three) (k : Cases s xs) :
    totalize a k.val = a k := dite_eq_left k.property

theorem measure_all (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (geo : F.UpperBounds π J μ v) :
    ∃ a b, F.Measurements π J μ v a b ∧
    ∃ T : Tests A.dg R.dk R.native.K.subtype F.j F.ι F.W (coefficients π J) F.action q v a b,
      Moderate (RadialGrowth.weight U.native.coord) (piAct fun k ↦ (T k).out) := by
  choose a b ha ht using F.measure_case h hv hπ hb hμ geo
  refine ⟨totalize a,totalize b,fun k ↦ ?_,?_⟩
  · rw [at_index,at_index]
    exact ha k
  refine Tests.assemble U.native.coord (fun k y ↦ (F.χ k).val (F.ι y))
    (fun k _ ↦ (F.χ k).unit _) ?_
  intro k
  rw [at_index,at_index]
  obtain ⟨T,hT⟩ := ht k
  exact ⟨T,fun _ ↦ hT⟩

attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
  StarExact.full_smul

/-- A simultaneous comparison with both actual integrals recorded. -/
def Measured (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (μ : ℝ) (v : MarkedCycle) :=
  ∃ a b, F.Measurements π J μ v a b ∧ Doubling A.dg π J s xs q v a b

omit [IsTopologicalAddGroup V] in
theorem Measured.combined {F : Family A U R s xs q} (r : F.Measured π J μ v) :
    F.Combined π J v := by
  obtain ⟨a,b,u,e⟩ := r
  exact ⟨a,b,u.first,e⟩

theorem measure (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (geo : F.UpperBounds π J μ v)
    (k : Cases s xs) (hd : F.PrincipalData π J v) : F.Measured π J μ v := by
  obtain ⟨a,b,ha,T,hm⟩ := F.measure_all h hv hπ hb hμ geo
  have := A.right
  have := U.σfinite
  refine ⟨a,b,ha,?_⟩
  cases hd with
  | @direct I _ L Y hc hp e he =>
    exact Doubling.iso (τ := fun r g ↦ (L r).τ g) (t := fun r g ↦ (Y r).τ g)
      T R.native.separates hc (fun r ↦ (L r).compact) (fun r ↦ (hp r).cell)
      (fun r ↦ (hp r).cycle) e he
  | @residual I _ Z L Y f p O _ P hC hp hi hf hsurj ho hk he hg hw hl =>
    exact Doubling.residual (H := fun r ↦ (Z.H r).G) (l := Z.l) (m := Z.m) (n := Z.n)
      (B := fun r ↦ (Z.d r).first) (C := fun r ↦ (Z.d r).second) (O := fun r ↦ (Z.d r).ambient)
      (f := f) (p := p) (dD := U.dg) (dk' := U.dk) (i' := U.native.K.subtype) (P := P)
      T hC (Z.splits h hv hμ hC k) R.native.separates L.compact hp.cell hi hf hsurj ho hk he
      continuous_subtypeVal Y.compact hm (Or.inl ⟨hg,hw⟩) hl hp.cycle
  | @filtered I _ Z L Y f p O _ P hC hp hi hf hsurj ho hk he Q₀ hA hl =>
    exact Doubling.residual (H := fun r ↦ (Z.H r).G) (l := Z.l) (m := Z.m) (n := Z.n)
      (B := fun r ↦ (Z.d r).first) (C := fun r ↦ (Z.d r).second) (O := fun r ↦ (Z.d r).ambient)
      (f := f) (p := p) (dD := U.dg) (dk' := U.dk) (i' := U.native.K.subtype) (P := P)
      T hC (Z.splits h hv hμ hC k) R.native.separates L.compact hp.cell hi hf hsurj ho hk he
      continuous_subtypeVal Y.compact hm (Or.inr ⟨Q₀,hA⟩) hl hp.cycle

end ClassicalGroup.Family

end BMSZ.Analysis.SectionTen.InductionStep
