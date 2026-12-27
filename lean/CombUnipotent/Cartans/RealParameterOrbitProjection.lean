import CombUnipotent.Cartans.RealParameterBorelOrbit

/-! # Splitting a basal representation by Cartan orbits -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Representation

variable {G I K T V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  {b : Basis I ℂ V} {c : Basis K ℂ W}

def select (b : Basis I ℂ V) (t : I → T) (e : T) : V →ₗ[ℂ] V :=
  b.constr ℂ fun i ↦ if t i = e then b i else 0

theorem select_basis (t : I → T) (e : T) (i : I) :
    select b t e (b i) = if t i = e then b i else 0 :=
  b.constr_basis ℂ _ i

theorem select_coord (t : I → T) (e : T) (j : I) (x : V) :
    b.repr (select b t e x) j = if t j = e then b.repr x j else 0 := by
  let f : V →ₗ[ℂ] ℂ := if t j = e then b.coord j else 0
  have h : b.coord j ∘ₗ select b t e = f := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,select_basis]
    by_cases h : i = j
    · subst i
      by_cases p : t j = e <;> simp [f,p]
    · by_cases p : t j = e <;> by_cases q : t i = e <;> simp [f,p,q,Basis.coord_apply,h]
  rw [← Basis.coord_apply,← LinearMap.comp_apply,h]
  by_cases p : t j = e <;> simp [f,p,Basis.coord_apply]

def Preserves (ρ : Representation ℂ G V) (b : Basis I ℂ V) (t : I → T) : Prop :=
  ∀ i j, edge ρ b i j → t j = t i

def selector {t : I → T} (h : Preserves ρ b t) (e : T) : ρ.IntertwiningMap ρ :=
  ⟨select b t e, fun g ↦ by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,select_basis]
    apply b.ext_elem
    intro j
    rw [select_coord]
    by_cases p : b.repr (ρ g (b i)) j = 0
    · by_cases q : t i = e <;> simp [p,q]
    · rw [h i j ⟨g,p⟩]
      by_cases q : t i = e <;> simp [q]⟩

theorem selector_basis {t : I → T} (h : Preserves ρ b t) (e : T) (i : I) :
    selector h e (b i) = if t i = e then b i else 0 := select_basis t e i

/-- A finite collection of intertwining maps with zero common kernel. -/
structure Copies (ρ : Representation ℂ G V) (τ : Representation ℂ G W) where
  E : Type
  [finite : Finite E]
  part : E → ρ.IntertwiningMap τ
  separates (x y : V) : (∀ e, part e x = part e y) → x = y

attribute [instance] Copies.finite

end BMSZ.Counting.Continuation.Wall
