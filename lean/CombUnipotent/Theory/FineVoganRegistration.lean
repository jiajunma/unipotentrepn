import CombUnipotent.Theory.FineVoganSeries
import CombUnipotent.Theory.FineVoganGeometric

/-! # Register the geometric triples directly at the paper's index -/

noncomputable section

namespace BMSZ.Theory.FineVogan
open Analysis (Kind)
open Counting Counting.BlockSigns
open scoped Classical
open SplitVogan
open CharacterSpace

open Orbit FinePure
variable {G I J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A : CharacterSpace G} {s : Kind} {xs : DualPart}
    {b : A.Block I} {D : LocalData} {h : DualOrbit xs (root s)}
    {t : Setup A xs s} {c : b.Chart D}
    {a : J → Bad.PAP (badDiagram h) s} {X : J → Action G}
    (d : ∀ j, Split t c h (a j) (X j))

/-- The fine compact type at a specified painting, determined from
the number of *trivial* coordinates in its Cartan character. -/
def fineType (t : Setup A xs s) (h : DualOrbit xs (root s))
    (a : Bad.PAP (badDiagram h) s) : Action t.family.K :=
  t.family.R ((order t).symm (slot h a))

/-- This registration depends only on the geometric model. There are
no Hom dimensions or subquotient labels in its list of triples. -/
def geometric : SplitVogan.System s (nb xs s) where
  G := G
  K := t.family.K
  incl := t.family.incl
  models := {z | ∃ j, z = (character (splitParam h (a j)),(d j).full,fineType t h (a j))}

theorem principal_eq : principal (fun j ↦ (d j).series) = geometric d := by
  unfold principal system geometric
  congr 1
  ext z
  constructor
  · rintro ⟨j,k,rfl,hk⟩
    have h₁ := (ranks (d j) k).1
    change Module.finrank ℂ (FineExterior.Hom t.family.incl (t.family.R k) (d j).full) = 1 at hk
    rw [h₁] at hk
    split at hk
    next he =>
      refine ⟨j,?_⟩
      rw [fineType,← he,Equiv.symm_apply_apply]
      rfl
    simp at hk
  · rintro ⟨j,rfl⟩
    refine ⟨j,(order t).symm (slot h (a j)),rfl,?_⟩
    exact ((ranks (d j) _).1).trans (ite_eq_left (Equiv.apply_symm_apply _ _))

def geometricLabel : I → (cartan s (nb xs s)).target := label (fun j ↦ (d j).series)

theorem geometric_vogan (sep : (geometric d).Separates) (j : J) :
    (d j).series.Vogan (cartan s (nb xs s)) (geometricLabel d) := by
  rw [← principal_eq d] at sep
  exact vogan (fun j ↦ (d j).series) sep j

end BMSZ.Theory.FineVogan
