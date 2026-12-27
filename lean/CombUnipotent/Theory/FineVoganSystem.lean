import CombUnipotent.Theory.FineVoganFactors
import CombUnipotent.Theory.FineConcrete

/-! # Matching exactly the same fine type in both full principal series -/

noncomputable section

namespace BMSZ.Theory.FineVogan
open Analysis (Kind)
open Counting Counting.BlockSigns
open scoped Classical
open SplitVogan
open CharacterSpace

open FineExterior (Family Hom Model)
variable {G I J : Type} [Group G] {A : CharacterSpace G} {s : Kind} {n : ℕ}
    {b : A.Block I} {r : Family A} {p : J → Param (Fin n)}
    {F : J → Action G} {a a' : J} {i : I}

/-- For registration we retain only the matching type of multiplicity one
in the given full model. The definition makes no reference to subquotients. -/
def system (s : Kind) (r : Family A) (p : J → Param (Fin n)) (F : J → Action G) :
    SplitVogan.System s n where
  G := G
  K := r.K
  incl := r.incl
  models := {z | ∃ a j, z = (character (p a),F a,r.R j) ∧
    Module.finrank ℂ (Hom r.incl (r.R j) (F a)) = 1}

def Occurs (r : Family A) (b : A.Block I) (F : J → Action G) (a : J) (i : I) : Prop :=
  ∃ w, A.Filtration b.π (F a) w ∧ i ∈ w.support ∧ 0 < r.degree (b.π i)

theorem matching {j : r.J} (hf : Occurs r b F a i) (hF : Model (F a) r)
    (hj : 0 < Module.finrank ℂ (Hom r.incl (r.R j) (b.π i))) :
    (character (p a),F a,r.R j) ∈ (system s r p F).models := by
  obtain ⟨w,hw,hi,_⟩ := hf
  obtain ⟨hadm,hone⟩ := hF.one
  refine ⟨a,j,rfl,Nat.le_antisymm ?_ (hj.trans_le (rank_le r j hw hi hadm))⟩
  rw [← hone]
  exact Finset.single_le_sum (f := fun t ↦ Module.finrank ℂ (Hom r.incl (r.R t) (F a)))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- The classical implication is applied to one simple representation,
one fixed compact type and the two actual full models. -/
theorem same (sep : (system s r p F).Separates) (pictures : ∀ a, Model (F a) r)
    (ha : Occurs r b F a i) (ha' : Occurs r b F a' i) :
    (relation s n).r (character (p a)) (character (p a')) := by
  obtain ⟨w,hw,hi,hd⟩ := ha
  obtain ⟨w',hw',hi',hd'⟩ := ha'
  obtain ⟨j,hj⟩ := positive r hd
  have hnon := Module.nontrivial_of_finrank_pos hj
  exact sep (continuous _) (continuous _)
    (matching ⟨w,hw,hi,hd⟩ (pictures a) hj)
    (matching ⟨w',hw',hi',hd'⟩ (pictures a') hj)
    (b.π i) (b.simple i) (subquotient hw hi) (subquotient hw' hi') hnon

/-- Outside the support of all the fine constituents we may use the
identity character. No label on that complement enters the argument. -/
def view (s : Kind) (r : Family A) (b : A.Block I)
    (p : J → Param (Fin n)) (F : J → Action G) (i : I) : Quotient (relation s n) :=
  if h : ∃ a, Occurs r b F a i then Quotient.mk (relation s n) (character (p h.choose))
  else Quotient.mk (relation s n) 1

theorem view_eq (sep : (system s r p F).Separates) (pictures : ∀ a, Model (F a) r)
    (ha : Occurs r b F a i) : view s r b p F i = Quotient.mk (relation s n) (character (p a)) := by
  have hx : ∃ a, Occurs r b F a i := ⟨a,ha⟩
  rw [view,dite_eq_left hx]
  exact @Quotient.sound _ (relation s n) _ _ (same sep pictures hx.choose_spec ha)

end BMSZ.Theory.FineVogan
