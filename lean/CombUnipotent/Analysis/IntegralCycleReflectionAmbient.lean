import CombUnipotent.Analysis.IntegralCycleReflectionProgram

/-! # Recovering the selected full equality from the marked doubling comparison -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep Symplectic
open scoped Classical Fibres
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

universe u
variable {G : Type} [Group G] {S A : Stage} {x : ℕ} {xs ys : DualPart}
  {s : PolarOrbit.Cover G S.space} {η : G →* ℂ} {O : OrbitRanks S.V ys}
  {ρ : S.native.K → G} {I : Type*} [Fintype I] {P : Paths S.V S.G I}
  (J : Indexed s O) (hρ : Covers s ρ) (hn : Normal s η) (hc : Correction s η)
  {Y : Smooth S} {X : Smooth A} {p : Paint (x :: xs)}
  (T : InductionStep.Theta S X x) (c : T.Characters p)
  (hs : p.Realizes S) (ha : p.tail.Realizes A) (hd : 2 ≤ S.sig.dim)
  (hp : P.Doubles) (hm : ∀ k, s.rep (ρ k) = (S.native.defining.data.rep k).val)

variable (R : Characters.Realization (S := S) P ((J.reduced hn).associated hρ))
  {D E : Type} [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {a : S.G →* (D →L[ℂ] D)} {b : S.G →* (E →L[ℂ] E)} {w : MarkedCycle}

/-- Full bounds at any two actual filtrations of the integral and smooth lifts.
The marking belongs to the geometric upper class. -/
def compared (P : Paths S.V S.G I) (hn : Normal s η)
    (a : S.G →* (D →L[ℂ] D)) (b : S.G →* (E →L[ℂ] E)) (w : MarkedCycle) : Prop :=
  ∃ (F : Layers S.V D) (f : Layers.Good P S.native.K.subtype (⇑a) F)
    (L : Layers S.V E) (g : Layers.Good P S.native.K.subtype (⇑b) L)
    (Z Y : (full s O).K),
    Valid s ρ ys f.compact ∧ (Y,w) ∈ paired s O S.sig.kind η ∧
      Comparison (LiftClasses.stabilizers s O ((associated J hρ).value f.compact)
        ((associated J hρ).value g.compact) Z Y)
        (((J.reduced hn).associated hρ).value f.compact) w

include R in
theorem read_valid [ContinuousSMul ℂ D] {F : Layers S.V D}
    (f : Layers.Good P S.native.K.subtype (⇑a) F)
    (hf : Valid s ρ ys f.compact) (ha : S.cycles.has a w) :
    ((J.reduced hn).associated hρ).value f.compact = w :=
  S.cycles.unique ((R.read _ _).mpr ⟨((R.read _ _).mp ha).1,F,f,hf,rfl⟩) ha

include R in
theorem compared.admits [ContinuousSMul ℂ D] (h : compared J hρ P hn a b w)
    (ha : S.cycles.has a w) : Stabilizer.admits J hρ P η b w := by
  obtain ⟨F,f,L,g,Z,Y,hf,hy,hb⟩ := h
  have h₁ := read_valid J hρ hn R f hf ha
  have h₂ := hb.2.2.2.1.trans ((congrArg forget h₁).trans hb.2.2.2.2.symm)
  have he : (associated J hρ).value g.compact = Y := (hb.1.agree h₂).2.1
  exact ⟨L,g,he.symm ▸ hy⟩

variable {B : Program S A} {u v : Witness X}

theorem ambient_integral (m : T.Ambient B u) :
    S.cycles.has ((Symplectic.target T.Ω).onQuotient m.matrix.matrix) (predicted B) := by
  have he : (m.first B.index).integral = predicted B :=
    (m.comparison.equalities B.setup B.member B.index B.in_tests).1.1
  rw [← he]
  exact m.integral

theorem comparison_integral (ht : T.Twists B) (k : T.ComparisonData B)
    (h : Predecessor A) (r : Result X) (hu : UniqueMetric X) (L : T.Integral v) :
    S.cycles.has ((Symplectic.target T.Ω).onQuotient L.matrix) (predicted B) := by
  obtain ⟨u,⟨m⟩⟩ := k ⟨v,T.source_data B v ht h r⟩
  exact m.matrix.change_pair L hu (ambient_integral T m)

include R hc c hp hm in
theorem comparison_pair (ht : T.Twists (p.program hs ha hd))
    (k : T.ComparisonData (p.program hs ha hd)) (h : Predecessor A)
    (r : Result X) (hu : UniqueMetric X) (L : T.Integral v)
    (e : compared J hρ P hn ((Symplectic.target T.Ω).onQuotient L.matrix)
      (Symplectic.full T.Ω T.input) (predicted (p.program hs ha hd))) :
    RealizedPair J hρ P η T.rep :=
  output_pair J hρ hn hc T c hs ha hd hp hm
    (compared.admits J hρ hn R e (comparison_integral T ht k h r hu L))

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
