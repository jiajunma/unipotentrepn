import CombUnipotent.Cartans.SpLetters

/-! # From a symplectic cross stabilizer to its inducing line -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

open Cartans Representation

variable {T A B G : Type} {t u c d l k : ℕ} {m : Bool}

namespace ParameterFrame

variable {e : B ⊕ G ≃ Space T A k} (v : ParameterFrame m e)

private def realLift (x : v.Stab) : Normal T A k := ((v.returns_iff x.val).mp x.property).choose

private theorem realLift_eq (x : v.Stab) :
    includeNormal (v.realLift x) * v.chart = v.chart * Wreath.block e x.val :=
  ((v.returns_iff x.val).mp x.property).choose_spec.2

/-- The unique real normalizer element ξ w ξ⁻¹ above a fixing element w. -/
def conjugate : v.Stab →* Normal T A k where
  toFun := v.realLift
  map_one' := by
    apply includeNormal_injective
    apply mul_right_cancel (b := v.chart)
    simpa using v.realLift_eq 1
  map_mul' x y := by
    apply includeNormal_injective
    apply mul_right_cancel (b := v.chart)
    rw [realLift_eq,map_mul,mul_assoc,realLift_eq,← mul_assoc,realLift_eq,mul_assoc,
      Subgroup.coe_mul,map_mul]

theorem conjugate_eq (x : v.Stab) :
    includeNormal (v.conjugate x) = v.chart * Wreath.block e x.val * v.chart⁻¹ :=
  eq_mul_inv_of_mul_eq (v.realLift_eq x)

theorem returns_conjugate (x : v.Stab) : v.Returns x.val (v.conjugate x) :=
  ((v.returns_iff _).mp x.property).choose_spec

theorem unique (w : v.Stab) (g : Normal T A k) (h : v.Returns w.val g) :
    g = v.conjugate w := by
  apply includeNormal_injective
  rw [v.conjugate_eq]
  exact eq_mul_inv_of_mul_eq h.2

def orbitLine [Fintype T] [Fintype B] [Fintype G] : Line (Cross B G) where
  K := v.Stab
  incl := v.Stab.subtype
  inj := v.Stab.subtype_injective
  sign := (imSign T A k).comp v.conjugate

end ParameterFrame

variable {e : B ⊕ G ≃ LayoutAxes t u c d l k}

/-- Comparison on grouped letters, prior to any restriction to the integral subgroup. -/
structure Ordered (v : ParameterFrame m e) (L : Line (Cross B G)) where
  chart : v.chart = 1
  data : v.data = base _ _ _ _ _
  small : L.K ≃* Domain t u c d l k
  incl (x : L.K) : Wreath.block e (L.incl x) = includeNormal (merge (small x))
  sign (x : L.K) : imSign _ _ _ (merge (small x)) = L.sign x

namespace Ordered

variable {v : ParameterFrame m e} {L : Line (Cross B G)} (D : Ordered v L)

include D in
theorem stabilizer : v.Stab = L.incl.range := by
  ext w
  rw [ParameterFrame.returns_iff,MonoidHom.mem_range]
  simp only [ParameterFrame.Returns,D.data,D.chart,one_mul,mul_one]
  constructor
  · rintro ⟨g,hg,he⟩
    obtain ⟨x,rfl⟩ := (merge_range g).mpr hg
    obtain ⟨y,rfl⟩ := D.small.surjective x
    exact ⟨y,Wreath.block_inj e ((D.incl y).trans he)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨merge (D.small x),(merge_range _).mp ⟨D.small x,rfl⟩,(D.incl x).symm⟩

def equiv : L.K ≃* v.Stab :=
  (MonoidHom.ofInjective L.inj).trans (MulEquiv.subgroupCongr D.stabilizer.symm)

theorem sign_eq (x : L.K) :
    imSign _ _ _ (v.conjugate (D.equiv x)) = L.sign x := by
  have he : v.conjugate (D.equiv x) = merge (D.small x) := by
    apply includeNormal_injective
    rw [v.conjugate_eq,D.chart,one_mul,inv_one,mul_one]
    exact D.incl x
  rw [he,D.sign]

include D in
theorem character [Fintype B] [Fintype G] :
    v.orbitLine.induced.character = L.induced.character := by
  symm
  refine CrossAction.transport _ _ _ _ D.equiv.toEquiv 1 ?_ ?_
  · intro x
    rw [mul_one,one_mul]
    rfl
  · intro x
    rw [line_char,line_char]
    exact D.sign_eq x

end Ordered

def lineC (t u c d l k : ℕ) : Line (Cross (CBad u l) (CGood t k c d)) :=
  (lineOf (BadC u l) (inducing_inj .absent (.across true) (u,(),l))).prod
    (lineOf (GoodC t k c d) (inducing_inj (.across true) (.same false) (t,k,(c,d))))

def lineM (t u c d l k : ℕ) : Line (Cross (MBad t c d) (MGood u k l)) :=
  (lineOf (BadM t c d) (inducing_inj .absent (.same false) (t,(),(c,d)))).prod
    (lineOf (GoodM u k l) (inducing_inj (.across false) (.across false) (u,k,l)))

def orderedC (t u c d l k : ℕ) :
    Ordered (standardC t u c d l k) (lineC t u c d l k) :=
  ⟨rfl,rfl,blocksC t u c d l k,embed_C,sign_C⟩

def orderedM (t u c d l k : ℕ) :
    Ordered (standardM t u c d l k) (lineM t u c d l k) :=
  ⟨rfl,rfl,blocksM t u c d l k,embed_M,sign_M⟩

end BMSZ.Counting.CartanSp
