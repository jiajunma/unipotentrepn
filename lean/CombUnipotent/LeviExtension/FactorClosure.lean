import CombUnipotent.Analysis.StarGenerationExact

/-! # Factoring the two integral presentations through the closed upper image -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.StarExact Analysis.StarExact.IntegralTests
open Analysis.SectionTen Analysis.QuotientDual Analysis.CompletedTensor
open MeasureTheory Topology

universe u

variable {U V W Z : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {B : Pairing U V} {C : Pairing W Z} {f : U →L[ℂ] W}
  {G E F : Type*} {X Y : Type u}
  [Group G] [MeasurableSpace G] [MeasurableMul G] {dg : Measure G} [dg.IsMulRightInvariant]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [PolynormableSpace ℂ Y]
  {A : G → Pairing E F}
  {a : G → U →L[ℂ] U} {b : G → W →L[ℂ] W}
  {D : Type*} [Group D] {s : D → U →L[ℂ] U} {s' : D → W →L[ℂ] W}
  {t : D → X →L[ℂ] X} {t' : D →* Y →L[ℂ] Y}
  {T : Type*} [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
  [IsTopologicalAddGroup E] [IsTopologicalAddGroup W] [IsTopologicalAddGroup T]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ W] [ContinuousConstSMul ℂ T]
  [FirstCountableTopology E] [FirstCountableTopology W]
  {l : W →L[ℂ] T}
  {π : G → E →L[ℂ] E} {ρ : G → T →L[ℂ] T} {τ : D → T →L[ℂ] T}

variable {L : WeakAC.{u} D} {α : BMSZ.Orbit.SYD.Cycle}

/-- Factor the map of the two integral quotients by the closed
upper image. Only the weak reading on that closure is required. -/
theorem factor_closure
    (P : Presents dg A B a s t) (Q : Presents dg A C b s' t')
    (hm : Exhausts f B C)
    (hf : ∀ g u, f (a g u) = b g (f u)) (he : ∀ k u, f (s k u) = s' k (f u))
    (hs : Function.Surjective l) (ho : IsOpenMap l) (hk : l.ker = f.range)
    (hl : ∀ g w, l (b g w) = ρ g (l w)) (ht : ∀ k w, l (s' k w) = τ k (l w))
    (hπ : ∀ g h x y, A g (π h x) y = A (g*h) x y)
    (hb : ∀ g h w, b g (b h w) = b (g*h) w)
    (hc : ∀ k g z, τ k (ρ g z) = ρ g (τ k z))
    (hcl : ∀ {d : X →L[ℂ] Y}, Function.Injective d →
      (∀ g x, d (t g x) = t' g (d x)) →
      ∃ m : ∀ g y, y ∈ d.range.topologicalClosure → t' g y ∈ d.range.topologicalClosure,
        L.has (restricted t' d.range.topologicalClosure m) α) :
    ∃ (d : X →L[ℂ] Y), Function.Injective d ∧ (∀ g x, d (t g x) = t' g (d x)) ∧
      ∃ m : ∀ g y, y ∈ d.range.topologicalClosure → t' g y ∈ d.range.topologicalClosure,
        L.has (restricted t' d.range.topologicalClosure m) α ∧
        ThirdQuotient (restricted t' d.range.topologicalClosure m) t'
          (fun k ↦ second π ρ (τ k) (hc k)) := by
  obtain ⟨p,⟨I₁⟩,hp⟩ := P
  obtain ⟨q,⟨I₂⟩,hq⟩ := Q
  obtain ⟨d,hi,hd,hd'⟩ := I₁.injection I₂ hm hf hp hq he
  obtain ⟨m,hm'⟩ := hcl hi hd'
  let S := d.range.topologicalClosure
  let e := S.subtypeL
  have em : ∀ k x, e (restricted t' S m k x) = t' k (e x) := fun _ _ ↦ rfl
  have hi' : IsClosedEmbedding e := S.isClosedEmbedding_subtype d.range.isClosed_topologicalClosure
  let u := (d.codRestrict S fun x ↦ d.range.le_topologicalClosure ⟨x,rfl⟩).comp p
  obtain ⟨L',hLs,hLo,hL⟩ := cokernel_descends (p := u) (d := e)
    hs ho hk hi'.isClosed_range I₂.onto I₂.opened (fun x ↦ hd x)
    (I₂.invariant π hπ hb) hl
  obtain ⟨h₁,h₂,h₃⟩ := cokAction_exact (d := e)
  exact ⟨d,hi,hd',m,hm',e,em,hi',h₁,h₂,h₃,fun _ _ ↦ rfl,L',hLs,hLo,
    cokernel_equivariant_of_descent hs em ht hc hi'.isClosed_range hq L' hL⟩

end BMSZ.Theory.LeviExtension
