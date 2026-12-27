import CombUnipotent.Analysis.SymplecticIntegral
import CombUnipotent.Analysis.QuotientDualTarget
import CombUnipotent.Analysis.IntegralCoinvariants

/-!
# Simultaneous conclusions of Proposition 6.12

The input and output use Definition 6.5 on the two groups. The output
action, paired quotient and quotient projection all use the same integral.
-/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory ClassicalSpace Heisenberg RootDensity

variable {l : ℕ}
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {hd : C.IsHoweDual D}
  {G H K : Type*} [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K] [CompactSpace K]
  {S T : Signature} {t : G → Analysis.Coord S.rank} {r : H → Analysis.Coord T.rank}

open Topology QuotientDual

/-- The radial part of Haar measure in the chosen chamber or subchamber. -/
structure Formula [MeasurableSpace G] (S : Signature)
    (t : G → Analysis.Coord S.rank) (dg : Measure G) where
  region : Set (Analysis.Coord S.rank)
  subset : region ⊆ S.chamber
  meas : MeasurableSet region
  b : ℝ
  pos : 0 < b
  integral : ∀ f : Analysis.Coord S.rank → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
    (∫⁻ g, ENNReal.ofReal (f (t g)) ∂dg) =
      ∫⁻ x, ENNReal.ofReal (f x * S.restricted region b x)

def Formula.cartan [MeasurableSpace G] {dg : Measure G} (L : Formula S t dg) :
    Cartan dg (S.restricted L.region L.b) :=
  S.cartan L.subset L.meas L.b t L.integral


variable {F : Adapted (C.howeSpace D hd) l}
  (X : Coordinates C S t) (Y : Coordinates D T r) (A : Oscillator (G × H) l)
  (e : T.kind = S.kind.dual) (hA : Implements F X.rep Y.rep A) (P : Cover F K)

variable [MeasurableSpace H] [OpensMeasurableSpace H] [MeasurableMul H]
    {E U : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
    {dh : Measure H} [dh.IsMulRightInvariant]
    {Ξ' : Analysis.Coord T.rank → ℝ} {Ξ : Analysis.Coord S.rank → ℝ}
    {μ : ℝ} (π : H →* (E →L[ℂ] E)) (J : Pairing E U)

def coefficients (h : H) : Pairing E U := J.comp (π h).toLinearMap

def source (A : Oscillator (G × H) l) (h : H) := (A.atPoint (1,h)).op.toContinuousLinearMap

def differences := relations fun h ↦ CompletedTensor.map (π h) (source A h)

def target (A : Oscillator (G × H) l) := A.move.target A.move_laws

omit [FiniteDimensional ℂ W] in
include P e hA in
theorem quotient
    (L : Formula T r dh)
    (hs : HC S.kind.alpha S.kind.beta (S.kind.nu S.dim) Ξ)
    (ht : HC T.kind.alpha T.kind.beta (T.kind.nu T.dim) Ξ')
    (hm : 0 < ActualMargins.first S T μ)
    {α β : Type*} (d : RadialPolynomial.Geometry t α) (d' : RadialPolynomial.Geometry r β)
    (hπ : ∀ x, Continuous fun h ↦ π h x)
    (hJ : Continuous fun p : E × U ↦ J p.1 p.2)
    (hf : Bounded d' T.kind.mult μ Ξ' π J) :
    ∃ (p : Seminorm ℂ (CompletedTensor E (Model l))) (q : Seminorm ℂ (CompletedTensor U (Model l)))
      (b : ℝ) (I : MatrixIntegral dh (coefficients π J) (fun y ↦ A.coeff (1,y)) p q b),
      0 < b ∧
      Bounded d S.kind.mult (corrected S T μ) Ξ ((target A).onQuotient I)
        (Pairing.reduce I.form) ∧
      ∃ f : (CompletedTensor E (Model l) ⧸ differences A π) →L[ℂ]
          (CompletedTensor E (Model l) ⧸ I.form.ker),
        IsQuotientMap f ∧ IsOpenMap f ∧
          ∀ x, f ((differences A π).mkQ x) = I.form.ker.mkQ x := by
  obtain ⟨f,p,q,hf,hb,hp,hq,h⟩ := hf
  have Q : Controlled (coefficients π J) f :=
    ⟨p,q,hp,hq,fun x ↦ (hf x).le,h,
      fun x u ↦ (hJ.comp ((hπ x).prodMk continuous_const)).measurable⟩
  obtain ⟨P₁,Q₁,b,I,hc,hi⟩ := proposition_6_12 X Y A e hA P L.cartan rfl hs ht
    (T.restrictedDensity L.subset L.pos) hm (d := d') hb Q
  refine ⟨P₁,Q₁,b,I,hc,(quotient_bound_iff (target A) I d hs.pos).mpr hi,?_⟩
  apply I.coinvariant_quotient π (source A)
  · intro x y v u
    change J (π x (π y v)) u = J (π (x*y) v) u
    rw [map_mul]
    rfl
  · intro x y v u
    change (A.atPoint (1,x)).coeff ((A.atPoint (1,y)).op v) u =
      (A.atPoint (1,x*y)).coeff v u
    rw [Implementer.coeff_apply,Implementer.coeff_apply,← A.mul]
    simp

end BMSZ.Analysis.Symplectic
