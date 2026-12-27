import CombUnipotent.Cartans.DoubleCosets

/-! # Transport of all signed double cosets through relabelling and restriction -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace Line

variable {V W X : Type} [Group V] [Group W] [Group X]

/-- A simultaneous change of coordinates in the ambient and inducing groups. -/
structure Reindex (L : Line V) (M : Line W) where
  ambient : V ≃* W
  small : L.K ≃* M.K
  incl (k : L.K) : ambient (L.incl k) = M.incl (small k)
  sign (k : L.K) : M.sign (small k) = L.sign k

variable {L : Line V} {M : Line W} {N : Line X}

def Chart.reindex (C : N.Chart L) (E : L.Reindex M) : N.Chart M where
  map := E.ambient.toMonoidHom.comp C.map
  base := E.ambient C.base
  lift k := E.small (C.lift k)
  square k := by
    change _ = E.ambient (C.map _) * E.ambient _
    rw [← E.incl,← map_mul,← map_mul,C.square]
  full w k h := by
    obtain ⟨k,rfl⟩ := E.small.surjective k
    change E.ambient _ * _ = E.ambient _ * E.ambient _ at h
    rw [← E.incl,← map_mul,← map_mul] at h
    exact C.full _ _ (E.ambient.injective h)
  signs k := (E.sign _).trans (C.signs k)

end Line

namespace DoubleCosets

variable {G H Z W G' : Type} [Group G] [Group H] [Group W] [Finite W] [Group G']
  {j : G → H} {U : Z → Row G} {R : Row H}

def reindex (D : DoubleCosets j U R) {M : Line W} (E : R.line.Reindex M) :
    DoubleCosets j U (⟨W,E.ambient.toMonoidHom.comp R.incl,M⟩ : Row H) where
  chart z := (D.chart z).reindex E
  square z g := congrArg E.ambient (D.square z g)
  apart z t u v k h := by
    obtain ⟨k,rfl⟩ := E.small.surjective k
    change E.ambient _ * E.ambient _ * M.incl (E.small k) = E.ambient _ * E.ambient _ at h
    rw [← E.incl,← map_mul,← map_mul,← map_mul] at h
    exact D.apart z t u v k (E.ambient.injective h)
  cover w := by
    obtain ⟨x,rfl⟩ := E.ambient.surjective w
    obtain ⟨z,u,k,hk⟩ := D.cover x
    refine ⟨z,u,E.small k,?_⟩
    change E.ambient _ * E.ambient _ * M.incl (E.small k) = E.ambient _
    rw [← E.incl,← map_mul,← map_mul,hk]

def restrict {U : Z → Row G} {R : Row G} (D : DoubleCosets id U R) (f : G' →* G) :
    DoubleCosets id (fun z ↦ (U z).pull f) (R.pull f) where
  chart := D.chart
  square z g := D.square z (f g)
  apart := D.apart
  cover := D.cover

end DoubleCosets

end BMSZ.Counting.Cartans
