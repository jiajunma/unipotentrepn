import CombUnipotent.Cartans.RealParameterSelected

/-! # The two cell filtrations from one partition and simple reflection matrices -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Representation JInduction
variable {G V W J C : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {r : J → G} {ρ : Representation ℂ G V}
  {τ : Representation ℂ G W} {I : C → Type} {Q : C → FDRep ℂ G}
  {b : Basis (Σ z, I z) ℂ V} {d : ∀ z, Basis (I z) ℂ (Q z).V}

def row (I : C → Type) (z : C) : I z ↪ Σ c, I c :=
  ⟨Sigma.mk z, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩

abbrev kept (I : C → Type) (p : C → Prop) := Σ z : {c // p c}, I z.val

def keep (I : C → Type) (p : C → Prop) : kept I p ↪ Σ c, I c where
  toFun i := ⟨i.1.val,i.2⟩
  inj' := by
    rintro ⟨⟨u,hu⟩,x⟩ ⟨⟨v,hv⟩,y⟩ h
    obtain ⟨e,he⟩ := Sigma.mk.inj h
    change u = v at e
    change HEq x y at he
    subst v
    cases eq_of_heq he
    rfl

theorem kept_iff (p : C → Prop) (i : Σ c, I c) : i ∈ Set.range (keep I p) ↔ p i.1 := by
  constructor
  · rintro ⟨⟨⟨z,h⟩,x⟩,rfl⟩
    exact h
  · intro h
    exact ⟨⟨⟨i.1,h⟩,i.2⟩,rfl⟩

structure Grouped (r : J → G) (ρ : Representation ℂ G V) (Q : C → FDRep ℂ G)
    (b : Basis (Σ z, I z) ℂ V) (d : ∀ z, Basis (I z) ℂ (Q z).V) where
  anchor (z : C) : I z
  partition (i j : Σ z, I z) : j ∈ cell ρ b i ↔ i.1 = j.1
  generator (s : J) (z : C) (x y : I z) :
    b.repr (ρ (r s) (b ⟨z,x⟩)) ⟨z,y⟩ = (d z).repr (realize (Q z) (r s) (d z x)) y

namespace Grouped

variable (D : Grouped r ρ Q b d)

def slice (z : C) : Slice r ρ (realize (Q z)) b (d z) where
  embedding := row I z
  origin := D.anchor z
  indices := by
    ext i
    rw [D.partition]
    constructor
    · rintro ⟨i,rfl⟩
      rfl
    · rintro h
      obtain ⟨u,x⟩ := i
      change z = u at h
      subst u
      exact ⟨x,rfl⟩
  simple s := D.generator s z

variable [Finite G] [∀ z, Fintype (I z)] (hr : Subgroup.closure (Set.range r) = ⊤)

def total : ByCells ρ Q where
  I := I
  basal := b
  localBasis := d
  entry g z i j := (D.slice z).entry hr g j i

def cut (p : C → Prop) (h : Selected ρ τ b (keep I p)) :
    ByCells τ (fun z : {c // p c} ↦ Q z.val) where
  I z := I z.val
  basal := h.basis
  localBasis z := d z.val
  entry g z i j := (h.entry g ⟨z,j⟩ ⟨z,i⟩).trans ((D.slice z.val).entry hr g j i)

end Grouped

end BMSZ.Counting.Continuation.Wall
