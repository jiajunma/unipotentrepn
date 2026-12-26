import CombUnipotent.Symmetric.Induction

/-! # Fixed coherent-continuation data in type A -/

noncomputable section

namespace BMSZ.Theory.A
open Orbit TypeA Counting Counting.JInduction Counting.Continuation Counting.Symmetric
open scoped Classical

variable {xs g b : DualPart} {p : ℕ} {hs : xs.SortedGE} {cv : Bool} {pq : Signs}

/-- Data common to general linear and unitary groups. No hypothesis
on the action, its cell subquotients, or the wall map occurs here. -/
structure Model (hs : xs.SortedGE) (p : ℕ) where
  ρ : space hs p
  cut : space hs p
  U : Type
  [irreds : Fintype U]
  C : Type
  [finite : Fintype C]
  cell : C → space hs p
  label : C → Index (secondary hs p).card (primary hs p).card
  I : {c // allowed (target hs p) (label c)} → Type
  [fibre (c) : Fintype (I c)]
  basis : Module.Basis (Σ c, I c) ℂ cut.V
  ev : cut.V →ₗ[ℂ] (U → ℂ)
  lift : U → Σ c, I c

attribute [instance] Model.irreds Model.finite Model.fibre

namespace Model
variable (M : Model hs p)

abbrev G := acting (secondary hs p) (primary hs p)
abbrev Slice := {c // allowed (target hs p) (M.label c)}
abbrev OnTop := {c : M.Slice // AtOrbit hs p (M.label c.val)}

def Filtration : Prop :=
  Nonempty (ByCells (realize M.ρ) M.cell) ∧
    ∃ f : ∀ c : M.Slice, Module.Basis (M.I c) ℂ (M.cell c.val).V,
      ∀ g c i j, M.basis.repr (realize M.cut g (M.basis ⟨c,j⟩)) ⟨c,i⟩ =
        (f c).repr (realize (M.cell c.val) g (f c j)) i

def Translation : Prop :=
  ∃ e : Evaluation ((realize M.cut).comp (wall (target hs p))) (Σ c, M.I c) M.U (M.U → ℂ),
    e.ev = M.ev ∧ e.irr = Pi.basisFun ℂ M.U ∧ e.basal = M.basis ∧ e.lift = M.lift

def FamiliesA : Prop :=
  ∃ (J Ω : Type) (_ : PartialOrder Ω) (r : J → G (hs := hs) (p := p))
    (ε : G (hs := hs) (p := p) →* ℂ) (F : Families (whole _ _) r ε Ω),
    Function.Injective F.family ∧ ∀ c, F.Paired (realize (M.cell c)) (M.label c)

/-- Witnesses for the three local hypotheses, all on the specified
data. In particular the wavefront formula will use the same lift. -/
structure Witness where
  total : ByCells (realize M.ρ) M.cell
  basis : ∀ c : M.Slice, Module.Basis (M.I c) ℂ (M.cell c.val).V
  entry (g c i j) : M.basis.repr (realize M.cut g (M.basis ⟨c,j⟩)) ⟨c,i⟩ =
    (basis c).repr (realize (M.cell c.val) g (basis c j)) i
  J : Type
  Ω : Type
  [order : PartialOrder Ω]
  r : J → G (hs := hs) (p := p)
  ε : G (hs := hs) (p := p) →* ℂ
  F : Families (whole _ _) r ε Ω
  single : Function.Injective F.family
  paired (c : M.C) : F.Paired (realize (M.cell c)) (M.label c)
  e : Evaluation ((realize M.cut).comp (wall (target hs p))) (Σ c, M.I c) M.U (M.U → ℂ)
  same : e.ev = M.ev ∧ e.irr = Pi.basisFun ℂ M.U ∧ e.basal = M.basis ∧ e.lift = M.lift

attribute [instance] Witness.order

theorem combine (ht : M.Translation) (hf : M.Filtration) (hd : M.FamiliesA) :
    Nonempty M.Witness := by
  obtain ⟨e,he⟩ := ht
  obtain ⟨⟨total⟩,b,hb⟩ := hf
  obtain ⟨J,Ω,o,r,ε,F,hs,hp⟩ := hd
  exact ⟨⟨total,b,hb,J,Ω,r,ε,F,hs,hp,e,he⟩⟩

variable {M}

def Witness.cells (w : M.Witness) : atPoint hs p M.ρ where
  cut := M.cut
  C := M.C
  cell := M.cell
  label := M.label
  total := w.total
  slice := { I := M.I, basal := M.basis, localBasis := w.basis, entry := w.entry }
  J := w.J
  simple := w.r
  sign := w.ε
  Ω := w.Ω
  family := w.F
  singleton := w.single
  dual := w.paired

abbrev Witness.evaluation (w : M.Witness) : w.cells.Translation M.U := w.e

theorem Witness.basal (w : M.Witness) : w.evaluation.basal = w.cells.slice.basal :=
  w.same.2.2.1

theorem Witness.coefficient (w : M.Witness) : Nat.card M.U = coeff hs p M.ρ :=
  w.cells.count w.evaluation

end Model
end BMSZ.Theory.A
