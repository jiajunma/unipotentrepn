import CombUnipotent.AC.SmoothCycles

/-! # The same left radical and the two finite quotients in the cycle formula -/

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

variable {hs : ClassicalCover (ClassicalLift.source S A)}
  {ht : ClassicalCover (ClassicalLift.target S A)}
  {u : GroupOf (ClassicalLift.source S A) (DualPart.momentDescent xs (finrank ℂ A.V)) →ₗ[ℂ]
      GroupOf (dualCover (ClassicalLift.target S A)) xs}

variable {σ : A.G →* (F →L[ℂ] F)} {J : Pairing E F}
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {r : Seminorm ℂ (CompletedTensor E (Analysis.Model P.dim))}
  {s : Seminorm ℂ (CompletedTensor F (Analysis.Model P.dim))} {c : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun h ↦ P.ω.coeff (1,h)) r s c)
  (hc : Contragredient P.source π σ J)

/-- Both pure-class formulas, the topological quotient, and the cycle computation
for the same maps. The left radical is that of the supplied integral. -/
def IntegralRead (P : SchrödingerPair S A) (π : A.G →* (E →L[ℂ] E))
    (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b)
    (e : Pol ι ≃ₗ[ℂ] vacuumPart P) (M : HC (ClassicalLift.source S A) X)
    (j : X →ₗ[ℂ] E) (T : HC (ClassicalLift.target S A) (Z.Full M))
    {J : Pairing E F} {dg : Measure A.G}
    {r : Seminorm ℂ (CompletedTensor E (Analysis.Model P.dim))}
    {s : Seminorm ℂ (CompletedTensor F (Analysis.Model P.dim))} {c : ℝ}
    (I : MatrixIntegral dg (coefficients π J) (fun h ↦ P.ω.coeff (1,h)) r s c)
    (hs : ClassicalCover (ClassicalLift.source S A))
    (ht : ClassicalCover (ClassicalLift.target S A))
    (xs : DualPart)
    (u : GroupOf (ClassicalLift.source S A) (DualPart.momentDescent xs (finrank ℂ A.V)) →ₗ[ℂ]
      GroupOf (dualCover (ClassicalLift.target S A)) xs) : Prop :=
  ∃ N : HC (ClassicalLift.target S A) (FinitePart S (full P.ω π)),
  ∃ R : HC (ClassicalLift.target S A) (FinitePart S ((Symplectic.target P.ω).onQuotient I)),
    N.FiniteLength ∧ R.FiniteLength ∧
    RealizesFinite P.target (full P.ω π) N (FinitePart S (full P.ω π)).subtype ∧
    RealizesFinite P.target ((Symplectic.target P.ω).onQuotient I) R
      (FinitePart S ((Symplectic.target P.ω).onQuotient I)).subtype ∧
    ∃ (p : HC.Projection T N) (q : HC.Projection N R),
      OnPair (Z := Z) hs ht M T p q xs u ∧
      (T.bounded xs → N.bounded xs ∧ R.bounded xs ∧
        (HC.sub p.respects.ker).bounded xs ∧ (HC.sub q.respects.ker).bounded xs) ∧
      (∀ w x, (p.p (Z.q M w x)).val = Analytic.pure P.ω π (e w).val (j x)) ∧
      (∀ w x, (q.p (p.p (Z.q M w x))).val = I.form.ker.mkQ (pureTensor (j x) (e w).val)) ∧
      ∃ f : Analytic.Lift P.ω π →L[ℂ] (CompletedTensor E (Analysis.Model P.dim) ⧸ I.form.ker),
        IsQuotientMap f ∧ IsOpenMap f ∧
        (∀ y, f ((differences P.ω π).mkQ y) = I.form.ker.mkQ y) ∧
        (∀ g y, f (full P.ω π g y) = (Symplectic.target P.ω).onQuotient I g (f y)) ∧
        ∀ z, (q.p z).val = f z.val

theorem read_of_projection (hu : UniformCycles (Z := Z) hs ht xs u)
    (hr : Z.Realizes M T) (hl : M.FiniteLength)
    (hb : M.bounded (DualPart.momentDescent xs (finrank ℂ A.V)))
    (h : IntegralProjection P π Z e M j T I) :
    IntegralRead P π Z e M j T I hs ht xs u := by
  obtain ⟨N,R,hn,hr',hi,hj,m,n,hm,ho,hq,hs',he,hf,hf'⟩ := h
  let p : HC.Projection T N := ⟨m,hm,ho⟩
  let q : HC.Projection N R := ⟨n,hq,hs'⟩
  refine ⟨N,R,hn,hr',hi,hj,p,q,(hu.2 X M hl hb T hr).2.2 _ _ N R p q,?_,he,hf,hf'⟩
  intro hT
  obtain ⟨hk,hN⟩ := p.seq.bounded_iff.mp hT
  obtain ⟨hl',hR⟩ := q.seq.bounded_iff.mp hN
  exact ⟨hN,hR,hk,hl'⟩

include he hx hv hc in
/-- The two projections for a supplied integral, with the same values on pure
classes. The moment hypothesis here allows arbitrary source and target shapes. -/
theorem integral_bounded (hr : Z.Realizes M T) (hl : M.FiniteLength)
    (hi : S.space.momentRight A.space ⁻¹' shapeClosure A.space ys ⊆
      S.space.momentLeft A.space ⁻¹' shapeClosure S.space xs)
    (hb : M.bounded ys) :
    T.bounded xs ∧
    ∃ N : HC (ClassicalLift.target S A) (FinitePart S (full P.ω π)),
    ∃ R : HC (ClassicalLift.target S A) (FinitePart S ((Symplectic.target P.ω).onQuotient I)),
      N.FiniteLength ∧ R.FiniteLength ∧
      RealizesFinite P.target (full P.ω π) N (FinitePart S (full P.ω π)).subtype ∧
      RealizesFinite P.target ((Symplectic.target P.ω).onQuotient I) R
        (FinitePart S ((Symplectic.target P.ω).onQuotient I)).subtype ∧
      ∃ (p : HC.Projection T N) (q : HC.Projection N R),
        N.bounded xs ∧ R.bounded xs ∧ (HC.sub p.respects.ker).bounded xs ∧
        (HC.sub q.respects.ker).bounded xs ∧
        (∀ w x, (p.p (Z.q M w x)).val = Analytic.pure P.ω π (e w).val (j x)) ∧
        (∀ w x, (q.p (p.p (Z.q M w x))).val = I.form.ker.mkQ (pureTensor (j x) (e w).val)) ∧
        ∃ f : Analytic.Lift P.ω π →L[ℂ] (CompletedTensor E (Analysis.Model P.dim) ⧸ I.form.ker),
          IsQuotientMap f ∧ IsOpenMap f ∧
          (∀ y, f ((differences P.ω π).mkQ y) = I.form.ker.mkQ y) ∧
          (∀ g y, f (full P.ω π g y) = (Symplectic.target P.ω).onQuotient I g (f y)) ∧
          ∀ z, (q.p z).val = f z.val := by
  obtain ⟨N,R,hn,hr',hN,hR,m,n,hm,ho,hq,hs',h₁,h₂,h₃⟩ :=
    integral_projection he hx hv I hc hr hl
  let p : HC.Projection T N := ⟨m,hm,ho⟩
  let q : HC.Projection N R := ⟨n,hq,hs'⟩
  have ht := IdealTransfer.polynomial_bound P Z e M hi hb he T hr
  obtain ⟨hk,hbN⟩ := p.seq.bounded_iff.mp ht
  obtain ⟨hk',hbR⟩ := q.seq.bounded_iff.mp hbN
  exact ⟨ht,N,R,hn,hr',hN,hR,p,q,hbN,hbR,hk,hk',h₁,h₂,h₃⟩

include he hx hv hc in
theorem integral_cycles (hu : UniformCycles (Z := Z) hs ht xs u)
    (hr : Z.Realizes M T) (hl : M.FiniteLength)
    (hb : M.bounded (DualPart.momentDescent xs (finrank ℂ A.V))) :
    IntegralRead P π Z e M j T I hs ht xs u :=
  read_of_projection I hu hr hl hb (integral_projection he hx hv I hc hr hl)

include he hx hv hc in
/-- All terms in (10.2) for the specified source coordinates, vacuum map and
integral. The same transferred ideal controls both successive images. -/
theorem regular_integral (h : DualPart.RegularDescent xs (finrank ℂ A.V))
    (ho : (shape S.space xs).Nonempty) (hl : M.FiniteLength)
    (hb : M.bounded (DualPart.momentDescent xs (finrank ℂ A.V))) :
    ∃ (hs : ClassicalCover (ClassicalLift.source S A))
      (ht : ClassicalCover (ClassicalLift.target S A))
      (u : GroupOf (ClassicalLift.source S A) (DualPart.momentDescent xs (finrank ℂ A.V)) →ₗ[ℂ]
      GroupOf (dualCover (ClassicalLift.target S A)) xs),
      UniformCycles (Z := Z) hs ht xs u ∧
      ∃ T : HC (ClassicalLift.target S A) (Z.Full M), Z.Realizes M T ∧ T.FiniteLength ∧
        T.bounded xs ∧
        IntegralRead P π Z e M j T I hs ht xs u := by
  obtain ⟨hs,ht⟩ := actual_sheets P.dual Z.chart.dual
  obtain ⟨u,hu⟩ := uniform_cycles (Z := Z) hs ht hv h ho
  obtain ⟨T,hr,hT⟩ := Z.algebraic_length hs ht hv X M hl
  refine ⟨hs,ht,u,hu,T,hr,hT,?_,integral_cycles he hx hv I hc hu hr hl hb⟩
  exact IdealTransfer.polynomial_bound P Z e M (regular_inclusion Z.chart.dual h ho) hb he T hr

open Analysis.ActualMargins

include he hx hv hc in
theorem convergent_cycles (hu : UniformCycles (Z := Z) hs ht xs u)
    (hr : Z.Realizes M T) (hl : M.FiniteLength)
    (hb : M.bounded (DualPart.momentDescent xs (finrank ℂ A.V)))
    (m : Measure A.G) [m.IsHaarMeasure]
    (h : Convergent A.native.geometry A.sig.kind.mult (A.sig.kind.nu A.sig.dim)
      S.sig.dim A.native.profile π J) :
    ∃ η, 0 < first S.sig A.sig η ∧
      Bounded A.native.geometry A.sig.kind.mult η A.native.profile π J ∧
      ∃ r s d, ∃ L : MatrixIntegral m (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) r s d,
        0 < d ∧ Projects P.ω L π ∧
        Contragredient P.target ((Symplectic.target P.ω).onQuotient L)
          ((Symplectic.target P.ω).onRight L) (Pairing.reduce L.form) ∧
        Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig η) S.native.profile
          ((Symplectic.target P.ω).onQuotient L) (Pairing.reduce L.form) ∧
        IntegralRead P π Z e M j T L hs ht xs u := by
  obtain ⟨η,hη,hb',r,s,d,L,hd,hp,hc',hs',hL⟩ := convergent_projection he hx hv hc hr hl m h
  exact ⟨η,hη,hb',r,s,d,L,hd,hp,hc',hs',read_of_projection L hu hr hl hb hL⟩

end BMSZ.AC.Model
