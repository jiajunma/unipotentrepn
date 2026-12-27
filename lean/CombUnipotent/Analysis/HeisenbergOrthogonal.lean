import CombUnipotent.Analysis.HeisenbergReal

/-! # A matrix criterion for a positive projective lift -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}

namespace Canonical
open Siegel

def euclidean (x y : PhaseSpace l) := dot x.1 y.1 + dot x.2 y.2

def rot (x : PhaseSpace l) : PhaseSpace l := (-x.2,x.1)

theorem rot_pair (x y : PhaseSpace l) : alternating x (rot y) = euclidean x y := by
  simp only [alternating,rot,euclidean,dot_comm y.1 x.1,
    show ∀ v w : Coord l, dot v (-w) = -dot v w by intros; simp [dot,Finset.sum_neg_distrib],
    sub_neg_eq_add]

theorem alt_ext {x y : PhaseSpace l} (h : ∀ z, alternating z x = alternating z y) : x = y := by
  exact Prod.ext (dot_ext (fun z ↦ by
    simpa [alternating,dot_comm z] using h (0,z)))
    (dot_ext (fun z ↦ by simpa [alternating] using h (z,0)))

variable (E : Canonical l)
def Orthogonal : Prop := ∀ x y, euclidean (E.act x) (E.act y) = euclidean x y

theorem commutes (h : E.Orthogonal) (x) : E.act (rot x) = rot (E.act x) := by
  apply alt_ext
  intro y
  obtain ⟨z,hz⟩ := E.equiv.surjective y
  rw [← show E.act z = y from hz,E.form,rot_pair,rot_pair,h]

theorem unitary (h : E.Orthogonal) {T : Implementer l} (ht : E.Implements T) :
    T.UnitaryFrame := by
  intro v
  obtain ⟨⟨q,p⟩,he⟩ := E.equiv.surjective (v,0)
  change E.act (q,p) = (v,0) at he
  have he' : E.act (-p,q) = (0,v) := by
    change E.act (rot (q,p)) = _
    rw [E.commutes h,he]; simp [rot]
  refine ⟨q,p,fun t ↦ ?_,fun t ↦ ?_⟩
  · have h₁ : E.act (t • q,t • p) = (t • v,0) := by
      change E.act (t • (q,p)) = _
      rw [map_smul,he]; simp
    rw [ht]
    simp [rayPoint,qline,point,h₁]
  · have h₂ : E.act (t • (-p),t • q) = (0,t • v) := by
      change E.act (t • (-p,q)) = _
      rw [map_smul,he']; simp
    rw [ht]
    simp only [rayPoint,pline,point,h₂]

theorem fixed (h : E.Orthogonal) :
    ∃ S, E.Implements S ∧ S.op (Vacuum.vector l) = Vacuum.vector l := by
  obtain ⟨T,ht⟩ := E.exists_implementer
  obtain ⟨S,he,hs⟩ := T.fixed_of_unitary (E.unitary h ht)
  exact ⟨S,by rw [Implements,he]; exact ht,hs⟩

theorem positive_of_factors (K J : Canonical l) (hk : K.Orthogonal) (hj : J.Orthogonal)
    (A : Implementer l) (ha : A.Positive) (he : ∀ a, E.point a = K.point (A.sym (J.point a))) :
    ∃ S, E.Implements S ∧ S.Positive := by
  obtain ⟨U,hu,hu'⟩ := K.fixed hk
  obtain ⟨V,hv,hv'⟩ := J.fixed hj
  refine ⟨(V.trans A).trans U,fun a ↦ ?_,(V.trans A).pos_right U (A.pos_left V ha hv') hu'⟩
  change U.sym (A.sym (V.sym a)) = _
  rw [hu,hv,he]

end Canonical

end BMSZ.Analysis.Heisenberg
