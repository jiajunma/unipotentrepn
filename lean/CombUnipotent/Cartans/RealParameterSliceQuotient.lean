import CombUnipotent.Cartans.RealParameterSliceAction

/-! # A cell is a quotient of the stable span it generates -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Representation

variable {G I K T V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  {b : Basis I ℂ V} {c : Basis K ℂ W}

variable {J : Type} {r : J → G}

namespace Slice

variable (D : Slice r ρ τ b c)


def middle := ρ.subrepresentation (basal b D.outer) D.stable

variable [Finite G] (hr : Subgroup.closure (Set.range r) = ⊤)

def quot : D.middle.IntertwiningMap τ :=
  ⟨D.project ∘ₗ (basal b D.outer).subtype, fun g ↦
    LinearMap.ext fun x ↦ D.commutes hr g x.val x.property⟩

theorem onto : Function.Surjective (D.quot hr) := by
  suffices h : LinearMap.range (D.quot hr).toLinearMap = ⊤ from LinearMap.range_eq_top.mp h
  rw [← top_le_iff,← c.span_eq,Submodule.span_le]
  rintro _ ⟨k,rfl⟩
  exact ⟨⟨b (D.embedding k),basic b (D.mem k)⟩,D.on k⟩

variable {S : Set I} (hs : ∀ g, ∀ x ∈ basal b S, ρ g x ∈ basal b S)

omit [Finite G] in
include hs in
theorem subset (h : D.embedding D.origin ∈ S) : basal b D.outer ≤ basal b S := by
  refine Submodule.span_mono (Set.image_mono ?_)
  exact fun _ he ↦ minimal hs h he

def inclusion (h : D.embedding D.origin ∈ S) :
    D.middle.IntertwiningMap (ρ.subrepresentation (basal b S) hs) :=
  ⟨Submodule.inclusion (D.subset hs h),fun _ ↦ rfl⟩

variable [FiniteDimensional ℂ V]

def subquotient (h : D.embedding D.origin ∈ S) :
    Subquotient (ρ.subrepresentation (basal b S) hs) τ where
  Z := basal b D.outer
  middle := D.middle
  inc := D.inclusion hs h
  quot := D.quot hr
  inj := fun _ _ e ↦ Subtype.ext (congrArg (fun z : basal b S ↦ z.val) e)
  onto := D.onto hr

end Slice

end BMSZ.Counting.Continuation.Wall
