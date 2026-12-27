import CombUnipotent.Cartans.RealParameterGrouped

/-! # Two-sided reachability and restriction along the right factor -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Representation JInduction
variable {G V W J C : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {r : J → G} {ρ : Representation ℂ G V}
  {τ : Representation ℂ G W} {I : C → Type} {Q : C → FDRep ℂ G}
  {b : Basis (Σ z, I z) ℂ V} {d : ∀ z, Basis (I z) ℂ (Q z).V}

open Relation

variable {H : Type} [Group H] {K : Type} {c : Basis K ℂ W}
  (π : Representation ℂ (H × G) W)

abbrev lhs := π.comp (MonoidHom.inl H G)
abbrev rhs := π.comp (MonoidHom.inr H G)

theorem mixed (k l : K) : both (lhs π) (rhs π) c k l ↔ reach π c k l := by
  constructor
  · apply ReflTransGen.mono
    rintro x y (⟨h,he⟩ | ⟨g,he⟩)
    · exact ⟨(h,1),he⟩
    · exact ⟨(1,g),he⟩
  · intro p
    induction p with
    | refl => exact .refl
    | @tail u v _ h ih =>
      obtain ⟨⟨f,g⟩,he⟩ := h
      let S := right (lhs π) (rhs π) c k
      have left : ∀ x ∈ basal c S, lhs π f x ∈ basal c S :=
        basis_stable fun _ hx _ h' ↦ ReflTransGen.tail hx (Or.inl ⟨f,h'⟩)
      have hs : c u ∈ basal c S := basic c ih
      have hu := left _ (right_stable k g _ hs)
      have hm : π (f,g) (c u) ∈ basal c S := by
        rw [show (f,g) = (f,1) * (1,g) by simp,map_mul]
        exact hu
      exact (in_basal c S _).mp hm _ he

def pulled {H : Type} [Group H] (φ : H →* G) (Q : C → FDRep ℂ G) (z : C) :
    FDRep ℂ H := FDRep.of ((realize (Q z)).comp φ)

def pull {H : Type} [Group H] (φ : H →* G) (D : ByCells ρ Q) :
    ByCells (ρ.comp φ) (pulled φ Q) where
  I := D.I
  basal := D.basal
  localBasis := D.localBasis
  entry g := D.entry (φ g)

def subselected {I K : Type} {b : Basis I ℂ V} (e : K ↪ I) {S : Set I}
    (h : S = Set.range e) (hs : ∀ g, ∀ x ∈ basal b S, ρ g x ∈ basal b S) :
    Selected ρ (ρ.subrepresentation (basal b S) hs) b e where
  inc := ⟨(basal b S).subtype,fun _ ↦ rfl⟩
  inj := Subtype.val_injective
  image := by
    change LinearMap.range (basal b S).subtype = _
    rw [Submodule.range_subtype,h]

end BMSZ.Counting.Continuation.Wall
