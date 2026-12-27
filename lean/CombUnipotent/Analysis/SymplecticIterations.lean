import CombUnipotent.Analysis.SymplecticRestriction

/-! # A common construction for the two orders of integration in (7.8) -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity

variable {l m n : ℕ} {G H L Y : Type*}
  [Group G] [Group H] [Group L] [Group Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
  {K K' K₀ : Type*} [TopologicalSpace K] [TopologicalSpace K'] [TopologicalSpace K₀]
  {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {u : Y → Coord U.rank} {s : L → Coord R.rank}
  {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}
open Real (exp)
open QuotientDual ActualMargins

variable [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
  {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {Ξ : Coord S.rank → ℝ} {Ξ' : Coord T.rank → ℝ} {μ : ℝ}
  {π : G →* (E →L[ℂ] E)} {J : Pairing E V}

namespace Two

local instance model_poly (a : ℕ) : PolynormableSpace ℂ (Model a) :=
  (schwartz_withSeminorms ℂ (Coord a) ℂ).toPolynormableSpace


/-- The three numerical conditions and the dimensions of the three signatures. -/
structure Margins (S T U : Signature) (μ : ℝ) : Prop where
  start : T.kind = S.kind.dual
  stop : U.kind = S.kind.dual
  initial : 0 < first S T μ
  middle : 0 < second S T U
  joint : S.kind.delta < first S T μ + second S T U

theorem Margins.last (h : Margins S T U μ) : S.kind = U.kind.dual := by
  rw [h.stop]
  cases S.kind <;> rfl

theorem Margins.mult (h : Margins S T U μ) : T.kind.mult = S.kind.mult := by
  rw [h.start,Kind.dual_mult]

/-- This records witnesses constructed by the proof, including a continuous
radial replacement of the initial growth bound. -/
structure Averages (dh : Measure H) (dg : Measure G) (π : G →* (E →L[ℂ] E))
    (J : Pairing E V) (B : Oscillator (H × G) l) (C : Oscillator (Y × H) m)
    (S T U : Signature) (t : H → Coord S.rank) (r : G → Coord T.rank)
    (μ : ℝ) (Ξ' : Coord T.rank → ℝ) where
  w : Coord T.rank → ℝ
  cont : Continuous w
  pos : ∀ x, 0 < w x
  bound : IsBounded S.kind.mult μ Ξ' w
  source : Controlled (coefficients π J) (w ∘ r)
  first : Controlled B.coeff (fun a ↦ exp (Analysis.joint S.kind.alpha S.kind.beta S.dim T.dim
    (t a.1) (r a.2)))
  last : Controlled (fun x ↦ C.coeff (1,x)) (fun x ↦ exp (-S.kind.alpha * U.dim * mass (t x)))
  I : Iterations dh dg source first last B.move (swapMove B)
  Ω : DoubleIntegral dh dg (coefficients π J) B.coeff (fun x ↦ C.coeff (1,x))

variable [CompactSpace K] [CompactSpace K']
  [BorelSpace G] [BorelSpace H] [SecondCountableTopology G]

theorem construct [SFinite dh] [SFinite dg] (h : Margins S T U μ)
    (M : Formula S t dh) (N : Formula T r dg)
    (hs : HC S.kind.alpha S.kind.beta (S.kind.nu S.dim) Ξ)
    (ht : HC T.kind.alpha T.kind.beta (T.kind.nu T.dim) Ξ')
    (h₁ : Measurable t) (h₂ : Measurable r)
    {α : Type*} (d : RadialPolynomial.Geometry r α)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hJ : Continuous fun p : E × V ↦ J p.1 p.2)
    (hf : Bounded d T.kind.mult μ Ξ' π J)
    (P : Oscillator.CartanFrames K B S.copies S.zeroWeights T.zeroWeights
      (t ∘ Prod.fst) (r ∘ Prod.snd))
    (Q : Oscillator.CartanFrames K' C U.copies U.zeroWeights S.zeroWeights
      (u ∘ Prod.fst) (t ∘ Prod.snd)) (hu : u 1 = 0) :
    Nonempty (Averages dh dg π J B C S T U t r μ Ξ') := by
  have hc : 0 < S.kind.mult := by
    have h := S.kind.alpha_pos
    unfold Kind.alpha at h
    linarith
  obtain ⟨f,p,q,hf,hb,hp,hq,hb'⟩ := hf
  have D : Controlled (coefficients π J) f :=
    ⟨p,q,hp,hq,fun x ↦ (hf x).le,hb',
      fun x v ↦ (hJ.comp ((hπ x).prodMk continuous_const)).measurable⟩
  have hj := T.restrictedDensity N.subset N.pos
  unfold Kind.alpha Kind.beta at ht hj
  rw [h.mult] at ht hj hb
  obtain ⟨w,D',hw,hp',hb'',_,_,_,_,_,A⟩ :=
    proposition_7_4_paper hc ht hj (S.restrictedDensity M.subset M.pos) hs
      M.cartan N.cartan h₁ h₂ h.initial h.middle h.joint
      (d := d) hb D (firstChart h.start P) (lastChart h.last Q hu)
      (fun x v ↦ (B.coeff_continuous x v).measurable)
      (fun x v ↦ ((C.coeff_continuous x v).comp (continuous_const.prodMk continuous_id)).measurable)
      B.move (swapMove B)
  obtain ⟨Q₁,Q₂,I,Ω,_⟩ := A
  exact ⟨w,hw,hp',hb'',D',Q₁,Q₂,I,Ω⟩

end Two
end BMSZ.Analysis.Symplectic
