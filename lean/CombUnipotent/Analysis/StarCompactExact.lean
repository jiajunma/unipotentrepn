import CombUnipotent.Analysis.StarCompactThird
import CombUnipotent.Analysis.StarCompactStrict

/-! # Exactness on the left and descent to the third full lift -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {U V W Z : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {B : Pairing U V} {C : Pairing W Z} {f : U →L[ℂ] W}
variable {G E F X Y : Type*}
  [MeasurableSpace G] {dg : Measure G}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F]
  [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [FirstCountableTopology X] [ContinuousSMul ℂ X] [CompleteSpace X]
  [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
  [FirstCountableTopology Y] [ContinuousSMul ℂ Y] [CompleteSpace Y] [T2Space Y]
  {A : G → Pairing E F}
  {a : G → U →L[ℂ] U} {b : G → W →L[ℂ] W}
  {p : CompletedTensor E U →L[ℂ] X} {q : CompletedTensor E W →L[ℂ] Y}
variable {D : Type*}
  {s : D → U →L[ℂ] U} {s' : D → W →L[ℂ] W}
  {t : D → X →L[ℂ] X} {t' : D → Y →L[ℂ] Y}
variable {T : Type*} [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
  [IsTopologicalAddGroup E] [IsTopologicalAddGroup W] [IsTopologicalAddGroup T]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ W] [ContinuousConstSMul ℂ T]
  [FirstCountableTopology E] [FirstCountableTopology W]
  {d : X →L[ℂ] Y} {l : W →L[ℂ] T}
  {π : G → E →L[ℂ] E} {ρ : G → T →L[ℂ] T} {τ : D → T →L[ℂ] T}

open CompletedTensor
variable [Group G] [MeasurableMul G] [dg.IsMulRightInvariant]

theorem IntegralTests.Presents.exact
    (P : IntegralTests.Presents dg A B a s t) (Q : IntegralTests.Presents dg A C b s' t')
    (hm : Exhausts f B C) (hclosed : ClosedImages t t')
    (hf : ∀ g u, f (a g u) = b g (f u)) (he : ∀ k u, f (s k u) = s' k (f u))
    (hs : Function.Surjective l) (ho : IsOpenMap l) (hk : l.ker = f.range)
    (hl : ∀ g w, l (b g w) = ρ g (l w)) (ht : ∀ k w, l (s' k w) = τ k (l w))
    (hπ : ∀ g h x y, A g (π h x) y = A (g*h) x y)
    (hb : ∀ g h w, b g (b h w) = b (g*h) w)
    (hc : ∀ k g z, τ k (ρ g z) = ρ g (τ k z)) :
    ThirdQuotient t t' (fun k ↦ second π ρ (τ k) (hc k)) := by
  obtain ⟨p,⟨I⟩,hp⟩ := P
  obtain ⟨q,⟨J⟩,hq⟩ := Q
  obtain ⟨d,hi,hd,hd'⟩ := I.injection J hm hf hp hq he
  have hC := hclosed d hd'
  obtain ⟨L,hLs,hLo,hL⟩ := cokernel_descends hs ho hk hC J.onto J.opened hd
    (J.invariant π hπ hb) hl
  obtain ⟨h₁,h₂,h₃⟩ := cokAction_exact (d := d)
  exact ⟨d,hd',strict_of_closed hi hC,h₁,h₂,h₃,fun _ _ ↦ rfl,L,hLs,hLo,
    cokernel_equivariant_of_descent hs hd' ht hc hC hq L hL⟩
end BMSZ.Analysis.StarExact
