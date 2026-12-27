import CombUnipotent.Analysis.OpenCellClosureTransport

/-! # Construction 7.6 and 7.7 imply 7.5 via the compact Hilbert criterion -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
open scoped InnerProductSpace
open StarExact

variable {H D A X Y E F : Type*} [Group H]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  {π : H → D →L[ℂ] D} {σ : H → A →L[ℂ] A} {ρ : H → X →L[ℂ] X}
  {B : Pairing D A} {T : Pairing E F} {M : Pairing X Y}
  {l : E →L[ℂ] X} {r : F →L[ℂ] Y} {L : E →L[ℂ] A} {R : F →L[ℂ] D}
variable {K Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {i : K → H} {j : A →L[ℂ] Q} {v : D →L⋆[ℂ] Q}
variable [Group K] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
variable {P : Set (ℝ → K)} {V : Set (ℝ → H)}
variable [PolynormableSpace ℂ A] [PolynormableSpace ℂ X] [PolynormableSpace ℂ D]
  [FirstCountableTopology A] [CompleteSpace A] [T2Space A]
  [FirstCountableTopology X] [CompleteSpace X]
variable {τ : H → F →L[ℂ] F}

omit [IsUniformAddGroup D] in
theorem Small.comparison
    (s : Small dk i π σ B P V j v) (h : Invariant M r ρ τ)
    (t : Tests T M l.toLinearMap r.toLinearMap)
    (hc : Continuous fun z : X × Y ↦ M z.1 z.2)
    (hρ : WeakOn ρ V) (hk : ∀ x, Continuous fun k ↦ ρ (i k) x)
    (h₁ : ∀ x, ρ (i 1) x = x)
    (e : Star T ≃L[ℂ] A) (f : Star T.flip ≃L[ℂ] D)
    (he : ∀ x y, T x y = B (f (T.flip.ker.mkQ y)) (e (T.ker.mkQ x)))
    (hf : ∀ g y, f (T.flip.ker.mkQ (τ g y)) = π g (f (T.flip.ker.mkQ y))) :
    ∃ g : A ≃L[ℂ] Star M, (∀ x, g (e (T.ker.mkQ x)) = M.ker.mkQ (l x)) ∧
      ∀ k a, g (σ k a) = h.action t k (g a) := by
  let : UniformSpace (X ⧸ M.ker) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (X ⧸ M.ker) := isUniformAddGroup_of_addCommGroup
  have := first_quotient M.ker
  have := polynormable_quotient M.ker
  have := Pairing.closed_kernel hc
  have : CompleteSpace (X ⧸ M.ker) := QuotientAddGroup.completeSpace_right _ M.ker.toAddSubgroup
  obtain ⟨g,hg,heq⟩ := s.equiv (U := X ⧸ M.ker) (h.paired t f hc hf)
    (φ := Invariant.inclusion t e) (Invariant.pairing t e f he)
    (h.weak t hρ) (h.orbit t hk) (h.identity t h₁)
  exact ⟨g,fun x ↦ (hg _).trans (Invariant.inclusion_mk t e x),heq⟩

/-- The two quotient identifications of Lemma 7.6 can be used as they
stand. No structure on the full radical quotient is an extra input. -/
theorem Small.of_realizes
    {α : H →* (E →L[ℂ] E)} {β : H →* (F →L[ℂ] F)}
    {γ : H →* (A →L[ℂ] A)} {δ : H →* (D →L[ℂ] D)}
    (s : Small dk i δ γ B P V j v) (h : Invariant M r ρ β)
    (t : Tests T M l.toLinearMap r.toLinearMap)
    (hc : Continuous fun z : X × Y ↦ M z.1 z.2)
    (hρ : WeakOn ρ V) (hk : ∀ x, Continuous fun k ↦ ρ (i k) x)
    (h₁ : ∀ x, ρ (i 1) x = x)
    (he : ∀ x y, T x y = B (R y) (L x))
    (hL : Induction.Realizes T L α γ) (hR : Induction.Realizes T.flip R β δ) :
    ∃ g : A ≃L[ℂ] Star M, (∀ x, g (L x) = M.ker.mkQ (l x)) ∧
      ∀ k a, g (γ k a) = h.action t k (g a) := by
  obtain ⟨_,e,el,_⟩ := hL
  obtain ⟨_,f,fr,hf⟩ := hR
  obtain ⟨g,hg,heq⟩ := s.comparison h t hc hρ hk h₁ e f
    (fun x y ↦ by rw [el,fr,he]) hf
  exact ⟨g,fun x ↦ by rw [← el,hg],heq⟩

omit [IsUniformAddGroup D] in
/-- A single comparison on completed tensors suffices, given both open
surjections in Lemma 7.6 and equivariance on the contragredient. -/
theorem Small.of_average
    (s : Small dk i π σ B P V j v) (h : Invariant M r ρ τ)
    (t : Tests T M l.toLinearMap r.toLinearMap)
    (hc : Continuous fun z : X × Y ↦ M z.1 z.2)
    (hρ : WeakOn ρ V) (hk : ∀ x, Continuous fun k ↦ ρ (i k) x)
    (h₁ : ∀ x, ρ (i 1) x = x)
    (he : ∀ x y, T x y = B (R y) (L x))
    (ol : IsOpenMap L) (sl : Function.Surjective L)
    (or' : IsOpenMap R) (sr : Function.Surjective R)
    (hf : ∀ g y, R (τ g y) = π g (R y)) :
    ∃ g : A ≃L[ℂ] Star M, (∀ x, g (L x) = M.ker.mkQ (l x)) ∧
      ∀ k a, g (σ k a) = h.action t k (g a) := by
  have kl : T.ker = L.toLinearMap.ker := by
    ext x
    rw [mem_radical,LinearMap.mem_ker]
    constructor
    · intro h
      apply s.paired.right
      intro d
      obtain ⟨y,rfl⟩ := sr d
      exact (he x y).symm.trans (h y)
    · intro h y
      change L x = 0 at h
      rw [he,h,map_zero]
  have kr : T.flip.ker = R.toLinearMap.ker := by
    ext y
    rw [mem_radical,LinearMap.mem_ker]
    constructor
    · intro h
      apply s.paired.left
      intro a
      obtain ⟨x,rfl⟩ := sl a
      exact (he x y).symm.trans (h x)
    · intro h x
      change R y = 0 at h
      change T x y = 0
      rw [he,h,map_zero]
      rfl
  obtain ⟨e,el⟩ := quotient_exact kl sl ol
  obtain ⟨f,fr⟩ := quotient_exact kr sr or'
  obtain ⟨g,hg,heq⟩ := s.comparison h t hc hρ hk h₁ e f
    (fun x y ↦ by rw [el,fr,he]) (fun g y ↦ by rw [fr,fr,hf])
  exact ⟨g,fun x ↦ by rw [← el,hg],heq⟩

end Closure
end BMSZ.Analysis.OpenCell
