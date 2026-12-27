import CombUnipotent.Theory.SplitVoganAction

/-! # The algebraic and representation-theoretic parts of Vogan separation -/

noncomputable section

namespace BMSZ.Theory.SplitVogan
open Analysis (Kind)
open Counting Counting.BlockSigns
open scoped Classical

/-- A canonical choice for the parameter-side target. Its points are
orbits of actual characters. The images of the parameters are continuous. -/
def cartan (s : Kind) (n : ℕ) : SplitX s n where
  target := Quotient (relation s n)
  X := Quotient.map character (by
    rintro _ _ ⟨g,hg,h⟩
    exact ⟨g,hg,action h⟩)

theorem cartan_eval (s : Kind) {n : ℕ} (x : Param (Fin n)) :
    (cartan s n).X (orbit (splitWeyl s n) x) =
      Quotient.mk (relation s n) (character x) := rfl

theorem injective (s : Kind) (n : ℕ) : (cartan s n).Vogan := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      intro e
      obtain ⟨g,hg,h⟩ := Quotient.exact (s := relation s n)
        (a := character x) (b := character y) e
      exact orbit_eq.mpr ⟨g,hg,carries_iff_pull.mpr h⟩

/-- An open quotient of a closed invariant subspace. -/
def Subquotient {G : Type} [Group G] (U X : Action G) : Prop :=
  ∃ Y : Action G, ∃ e : Y.V →L[ℂ] X.V,
    Y.Intertwines X e ∧ Topology.IsClosedEmbedding e ∧ Y.Quotient U

/-- Data eligible for the classical theorem. A registered triple consists
of the split character (after removing a fixed twist), its normalized full
principal series, and the matching fine compact type. -/
structure System (s : Kind) (n : ℕ) where
  G : Type
  [group : Group G]
  K : Type
  [kg : Group K]
  incl : K →* G
  models : Set (Character n × Action G × Action K)

attribute [instance] System.group System.kg

/-- Restricted direction of Vogan's theorem used on Counting p. 62.
A *single* irreducible representation must occur as a subquotient of
both registered full series and contain the specified common fine type. -/
def System.Separates {s : Kind} {n : ℕ} (S : System s n) : Prop :=
  ∀ {χ ψ : Character n} {X Y : Action S.G} {T : Action S.K},
    Continuous χ → Continuous ψ → (χ,X,T) ∈ S.models → (ψ,Y,T) ∈ S.models →
    ∀ U : Action S.G, U.Simple → Subquotient U X → Subquotient U Y →
    Nontrivial (FineExterior.Hom S.incl T U) → (relation s n).r χ ψ

end BMSZ.Theory.SplitVogan
