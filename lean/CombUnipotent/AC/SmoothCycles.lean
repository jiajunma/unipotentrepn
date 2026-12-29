import CombUnipotent.AC.UniformCycles

/-! # The smooth finite quotient in Lemma 8.5 and the first arrow of (10.2) -/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open Analysis.StarExact.Decay Analysis.QuotientDual
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer.SquareRoot ClassicalGroup
open scoped TensorProduct

variable {S A : ClassicalGroup} {E F X Y : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

variable {P : SchrödingerPair S A} {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {a : ClassicalLift.Points A → Pol ι → Pol ι}
  {b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a}
  {Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b}
  {e : Pol ι ≃ₗ[ℂ] vacuumPart P}
  {π : A.G →* (E →L[ℂ] E)}
  {M : HC (ClassicalLift.source S A) X} {j : X →ₗ[ℂ] E}
  {T : HC (ClassicalLift.target S A) (Z.Full M)}
  {xs ys : DualPart}

open Orbit Orbit.Levi OrbitFibre Bundles Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Fibres
open Analysis MeasureTheory Analysis.RootDensity Topology

set_option maxHeartbeats 1200000

variable [SMulCommClass (Poly A.V) (Poly S.V) (Pol ι)]
  [IsScalarTower ℂ (Poly A.V) (Pol ι)] [IsScalarTower ℂ (Poly S.V) (Pol ι)]
  [SMulCommClass (Poly A.V) ℂ (Pol ι)]

variable (he : Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e)
  (hx : RealizesFinite P.source π M j)
  (hv : Cycle.Stabilizer.VacuumSquares (ClassicalLift.source S A) (ClassicalLift.target S A)
    A.space.gradingSignature S.space.gradingSignature)

open LocalAssumptions

include he hx hv in
/-- The last assertion of Lemma 8.5 in the specified finite coordinates.
Only the annihilator support on the full quotient uses the reverse direction. -/
theorem smooth_bounded [DenseOrbit (ClassicalLift.target S A)]
    (hπ : CasselmanWallach P.source π)
    (ho : (shape S.space xs).Nonempty)
    (hi : S.space.momentRight A.space ⁻¹' shapeClosure A.space ys ⊆
      S.space.momentLeft A.space ⁻¹' shapeClosure S.space xs)
    (hl : M.FiniteLength) (hb : M.bounded ys) :
    ∃ T : HC (ClassicalLift.target S A) (Z.Full M),
      Z.Realizes M T ∧ T.FiniteLength ∧ T.bounded xs ∧
    ∃ N : HC (ClassicalLift.target S A) (FinitePart S (full P.ω π)),
      N.FiniteLength ∧ RealizesFinite P.target (full P.ω π) N (FinitePart S (full P.ω π)).subtype ∧
      N.bounded xs ∧ ∃ p : HC.Projection T N, (HC.sub p.respects.ker).bounded xs ∧
        ∀ w x, (p.p (Z.q M w x)).val = Analytic.pure P.ω π (e w).val (j x) := by
  obtain ⟨hs,ht⟩ := actual_sheets P.dual Z.chart.dual
  obtain ⟨T,⟨hr,hT,hA⟩,_⟩ := Z.lemma_8_5_full hs ht hv ho hi M hl hb
  obtain ⟨N,hn,hN,f,⟨hf,ho,hf'⟩,_⟩ := smooth_projection he hx hv hr hπ hl
  let p : HC.Projection T N := ⟨f,hf,ho⟩
  obtain ⟨hk,hb'⟩ := p.seq.bounded_iff.mp hA
  exact ⟨T,hr,hT,hA,N,hn,hN,hb',p,hk,hf'⟩

variable {hs : ClassicalCover (ClassicalLift.source S A)}
  {ht : ClassicalCover (ClassicalLift.target S A)}
  {u : GroupOf (ClassicalLift.source S A) (DualPart.momentDescent xs (finrank ℂ A.V)) →ₗ[ℂ]
      GroupOf (dualCover (ClassicalLift.target S A)) xs}

include he hx hv in
/-- Reading the smooth cycle without any convergence condition. -/
theorem smooth_cycles (hu : UniformCycles (Z := Z) hs ht xs u)
    (hr : Z.Realizes M T) (hπ : CasselmanWallach P.source π) (hl : M.FiniteLength)
    (hb : M.bounded (DualPart.momentDescent xs (finrank ℂ A.V))) :
    ∃ N : HC (ClassicalLift.target S A) (FinitePart S (full P.ω π)),
      RealizesFinite P.target (full P.ω π) N (FinitePart S (full P.ω π)).subtype ∧
    ∃ (p : HC.Projection T N) (q : HC.Projection N N),
      (∀ w x, (p.p (Z.q M w x)).val = Analytic.pure P.ω π (e w).val (j x)) ∧
      q.p = LinearMap.id ∧ OnPair (Z := Z) hs ht M T p q xs u := by
  obtain ⟨N,_,hN,f,⟨hf,ho,hf'⟩,_⟩ := smooth_projection he hx hv hr hπ hl
  let p : HC.Projection T N := ⟨f,hf,ho⟩
  let q : HC.Projection N N :=
    ⟨LinearMap.id,⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩,fun y ↦ ⟨y,rfl⟩⟩
  exact ⟨N,hN,p,q,hf',rfl,(hu.2 X M hl hb T hr).2.2 _ _ N N p q⟩

end BMSZ.AC.Model
