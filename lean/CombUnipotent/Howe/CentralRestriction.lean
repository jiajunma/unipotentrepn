import CombUnipotent.Howe.CentralProjection

/-! # Preservation of invariant subspaces and proper ideals -/

noncomputable section
namespace BMSZ.Theory.CentralTrace
open Paper.JAMS Paper.JAMS.AdjointSpace UniversalEnvelopingAlgebra
open scoped Classical InnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing
variable {L U : Type} [Ring U] [Algebra ℂ U] {g : L → U} {d : L → L}

variable (hg : Algebra.adjoin ℂ (Set.range g) = ⊤) (hr : ∀ u, Realized g d u)

variable (P : Model g d) (N : Submodule ℂ U)
  (h : ∀ x, ∀ v ∈ N, g x * v - v * g x ∈ N)

include h in
theorem invariant_comap (x : L) (v : P.V) (hv : v ∈ N.comap P.q) :
    P.d x v ∈ N.comap P.q := by
  rw [Submodule.mem_comap,P.equiv]
  exact h x _ hv

def onInvariant : Model g d where
  V := ↥(N.comap P.q)
  q := P.q.domRestrict (N.comap P.q)
  d x := (P.d x).restrict (invariant_comap P N h x)
  adj x v w := P.adj x v.val w.val
  equiv x v := P.equiv x v.val

include h in
theorem project_mem {u : U} (hu : u ∈ N) : (project hg hr u).val ∈ N := by
  obtain ⟨P,w,rfl⟩ := hr u
  obtain ⟨v,hv,he⟩ := split_model (onInvariant P N h) hg ⟨w,hu⟩
  have eq : project hg hr (P.q w) = ⟨_,hv⟩ := (project_eq hg hr).mpr he
  rw [eq]
  exact v.prop

theorem project_ideal (I : TwoSidedIdeal U) {u : U} (hu : u ∈ I) :
    (project hg hr u).val ∈ I :=
  project_mem hg hr (I.asIdeal.restrictScalars ℂ)
    (fun x v hv ↦ commutator_in_ideal I (g x) v hv) hu

end BMSZ.Theory.CentralTrace
