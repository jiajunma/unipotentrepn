import CombUnipotent.Analysis.IntegralTenActualTrace

/-! # A compact presentation of the weighted ambient integral on every summand -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical ComplexConjugate
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology
open BMSZ.Analysis.Positive RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial Symplectic.Two ActualMargins Heisenberg.TensorIdentification
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

namespace Trace
variable {l m n : ℕ} {G H L Y : Type*}
  [Group G] [Group H] [Group L] [Group Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
  {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [ContinuousInv K]
  [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
  {dk : Measure K} [IsFiniteMeasure dk] {i : K →* L}
  {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {u : Y → Coord U.rank} {s : L → Coord R.rank}
  {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}
open Real (exp)
open QuotientDual ActualMargins

variable [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
  {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {Ξ : Coord S.rank → ℝ} {Ξ' : Coord T.rank → ℝ} {μ : ℝ}
  {π : G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [MeasurableSpace L] {Ξ₀ : Coord R.rank → ℝ}
  (X : Product l m ≃L[ℂ] Model n)
  {j : G →* L} {ι : Y →* L} (hsplit : Splits X O B C j ι)

variable {α β γ : Type*} (d : RadialPolynomial.Geometry t α)
  (d' : RadialPolynomial.Geometry r β) (d₀ : RadialPolynomial.Geometry s γ)

variable {F : Realization B C O dh dg S T U R t r u s Ξ Ξ' Ξ₀}
  (N : Normalization F j ι)
  [ContinuousSMul ℂ E] [IsTopologicalAddGroup V]
  (χ : UnitaryCharacter L) (δ : UnitaryCharacter G)
  (Z : Two.Averages dh dg (δ.twist π) J B C S T U t r μ Ξ')
  (D : Controlled (coeff X O) (ambientRate S T U (R := R) s t))

omit [IsTopologicalAddGroup V] in
theorem assemble
    (P : Pairing (Full (Symplectic.source O)) (Z.I.target.Right 1))
      (hP : QuotientDual.Paired (trivialAction O)
        (Z.I.ambient D hsplit.first (laws X O j)).right P)
      (hm : Presents dg (coefficients (δ.twist π) J) P
        (fun g ↦ trivialAction O (j g)) (fun y ↦ trivialAction O (ι y))
        ((Symplectic.target C).onQuotient Z.I.left))
      (hg : ∀ g x v, P (trivialAction O (j g)
        ((relations (Symplectic.source O)).mkQ (X x))) (Z.I.target.projDual 1 v) =
          Z.I.target.form g x v)
    (hi : Continuous i) (he : ∀ g, δ.val g = χ.val (j g)) :
    Represented X χ δ Z dk i j ι O := by
  have hc := compact_of_ambient (dk := dk) (i := i) (Z.I.ambient D hsplit.first (laws X O j))
    hi hP χ.val χ.cont
  have ht := hm.weighted χ.val δ he
  unfold Represented
  refine ⟨P,weightedDual χ.val (Z.I.ambient D hsplit.first (laws X O j)).right,hc,ht,?_⟩
  intro g x v
  change P (χ.val (j g) • trivialAction O (j g)
    ((relations (Symplectic.source O)).mkQ (X x))) (Z.I.target.projDual 1 v) = _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact congrArg₂ (· * ·) (he g).symm (hg g x v)

theorem represented (h : Z.Matching X hsplit D) (e : Identified X Z hsplit D d Ξ)
    (hi : Continuous i) (he : ∀ g, δ.val g = χ.val (j g)) :
    Represented X χ δ Z dk i j ι O := by
  refine Exists.elim (traced (π := δ.twist π) (J := J) X hsplit d Z D h e) ?_
  intro P hp
  exact assemble X hsplit χ δ Z D P hp.1 hp.2.1 hp.2.2 hi he

end Trace

namespace ClassicalGroup.Diagram
variable {A S U R : ClassicalGroup} {l m n : ℕ} (d : Diagram S A U R l m n)
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]
variable (γ : UnitaryCharacter A.G)
variable (Z : d.Integrals γ π J μ)
variable (χ : UnitaryCharacter R.G)

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem present {κ : ℕ} (p : d.Phases) (hs : Split S.sig A.sig U.sig κ)
    (hi : Positive.Irreducible (trivialFull d.ambient))
    (he : ∀ g, γ.val g = χ.val (d.j g)) (h : d.Verified γ Z) :
    ∃ X : Product l m ≃L[ℂ] Model n, Splits X d.ambient d.first d.second d.j d.ι ∧
      Trace.Represented X χ γ Z R.dk R.native.K.subtype d.j d.ι d.ambient := by
  have := S.right
  have : CompactSpace R.native.K := R.native.compact
  have : SecondCountableTopology R.native.K :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  obtain ⟨X,hX,D,H⟩ := h
  have r : Appears S.sig A.sig U.sig S.sig.dim κ := .inl ⟨hs,rfl⟩
  obtain ⟨hr,hb⟩ := r.ambient d.signature
  have I := lemma_7_10 X hX S.native.geometry (d.normalization p) Z D r.member hr hb S.nonzero hi
  exact ⟨X,hX,Trace.represented X hX S.native.geometry χ γ Z D
    H.comparison I continuous_subtypeVal he⟩

end ClassicalGroup.Diagram

namespace ClassicalGroup.Family
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {v : MarkedCycle}
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]

variable (F : Family A U R s xs q)
open Moment.Cycle.Stabilizer.FamilyBounds
variable (k : Cases s xs) (Z : (F.d k).Integrals (F.γ k) π J μ)
omit [PolynormableSpace ℂ E] [FirstCountableTopology E]

theorem Outputs.present {F : Family A U R s xs q} (p : F.Outputs π J μ v)
    (h : Setup s xs q) (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (k : Cases s xs) (Z : (F.d k).Integrals (F.γ k) π J μ) :
    ∃ X : Product (F.l k) (F.m k) ≃L[ℂ] Model (F.n k),
      Splits X (F.d k).ambient (F.d k).first (F.d k).second F.j F.ι ∧
      Trace.Represented X (F.χ k) (F.γ k) Z R.dk R.native.K.subtype F.j F.ι (F.d k).ambient := by
  have he : ∀ g, (F.γ k).val g = (F.χ k).val ((F.d k).j g) := by
    rw [F.left k]
    exact F.twist k
  have t := (F.d k).present (F.γ k) Z (F.χ k) (F.phase k)
    (F.split h hv k) (F.simple k) he ((p k).2 Z).1.1
  rwa [F.left k,F.right k] at t

omit [IsTopologicalAddGroup V] in
theorem Outputs.weak {F : Family A U R s xs q} (p : F.Outputs π J μ v)
    (ht : AmbientTests F) (k : Cases s xs) (Z : (F.d k).Integrals (F.γ k) π J μ) :
    F.W.has (weighted (choice U k.val.2)
      ((Symplectic.target (F.d k).second).onQuotient Z.I.left)) (SectionTen.target s xs q v k.val) := by
  have he : (F.χ k).val.comp F.ι = choice U k.val.2 :=
    MonoidHom.ext (output_test F ht k)
  rw [← he]
  exact F.forgets k ((p k).2 Z).2.second.integral

end ClassicalGroup.Family

end BMSZ.Analysis.SectionTen.InductionStep
