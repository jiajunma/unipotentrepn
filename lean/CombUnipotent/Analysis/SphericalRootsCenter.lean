import CombUnipotent.Analysis.SphericalRootsCharacter

/-! # Continuous real characters annihilate the root spaces -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real MeasureTheory MeasureTheory.Measure Filter Topology Bruhat

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {B K M L : Subgroup G} [LocallyCompactSpace B]
  {C : Triangular.Chart B (w o)} {D : ANCoordinates B K}
  {O : Opposite C K M L} {χ : G → ℝ}
  (hc : Continuous χ) (hm : ∀ x y, χ (x*y) = χ x + χ y)

theorem word_commute (D : ANCoordinates B K) (ps : List (Letter C K))
    (x : Coord (Word.dim (letters D ps))) :
    Commute (axis C (dual (restriction C χ hc hm))) (Word.eval (letters D ps) x) := by
  induction ps with
  | nil => exact Commute.one_right _
  | cons p ps ih =>
    let q := Word.partition (Word.dim (letters D ps)) p.factor.root.m p.factor.root.n
    change Coord (Word.dim (letters D ps) + (p.factor.root.m + p.factor.root.n)) at x
    obtain ⟨⟨y,z⟩,rfl⟩ := q.symm.surjective x
    rw [show q = _ from rfl,read_letter D p ps y z]
    exact (p.factor.commute (p.factor.reflect_fixed hc hm) z).mul_right (ih y)

namespace Expression
variable (E : Expression D O)

include E in
theorem unipotent_commute (x : Coord n) :
    Commute (axis C (dual (restriction C χ hc hm))) (C.split (0,x) : G) := by
  have h (y : Coord n) : Commute (axis C (dual (restriction C χ hc hm)))
      ((O.longest : G) * (C.split (0,y) : G)) := by
    obtain ⟨a,ha⟩ := (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) E.perm).surjective y
    have he := E.relation a
    rw [ha,Opposite.element,opposite] at he
    rw [← mul_right_cancel he]
    exact word_commute hc hm D _ a
  have h₀ := h 0
  rw [C.one,Subgroup.coe_one,mul_one] at h₀
  simpa only [inv_mul_cancel_left] using (h₀.inv_right.mul_right (h x))

include E in
theorem root_zero (a : R.Positive) : R.rootVal (dual (restriction C χ hc hm)) a = 0 := by
  let t := dual (restriction C χ hc hm)
  have he := E.unipotent_commute hc hm 1
  have h : C.axis t * C.split (0,1) = C.split (0,1) * C.axis t := Subtype.ext he
  have hh := C.conjugate t 0 1
  change (C.axis t)⁻¹ * C.split (0,1) * C.axis t = _ at hh
  rw [mul_assoc,← h,inv_mul_cancel_left] at hh
  have hz : (1 : Coord n) = dilate (w o t) 1 := congrArg Prod.snd (C.split.injective hh)
  obtain ⟨i,rfl⟩ := o.surjective a
  have hi := congrFun hz i
  symm at hi
  simp only [Pi.one_apply,dilate,mul_one,exp_eq_one_iff,neg_eq_zero,w] at hi
  exact hi

end Expression

theorem common_kernel (o : Order R n) {t : Coord R.rank} (h : ∀ a, R.rootVal t a = 0)
    (ht : t ≠ 0) : R.rank = 1 ∧ IsEmpty (Fin n) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
  change t i ≠ 0 at hi
  have hp : 0 < R.pair := by unfold Signature.pair; cases R.kind <;> decide
  have he (j k : Fin R.rank) (hjk : j < k) : t j = 0 ∧ t k = 0 := by
    let l := (⟨k,Finset.mem_Ioi.mpr hjk⟩ : ↥(Finset.Ioi j))
    have ha : t j + t k = 0 := h ⟨j,.inl ⟨l,true,⟨0,hp⟩⟩⟩
    have hb : t j - t k = 0 := h ⟨j,.inl ⟨l,false,⟨0,hp⟩⟩⟩
    constructor <;> linarith
  have hall (j) : i = j := by
    rcases lt_trichotomy i j with e|e|e
    · exact (hi (he i j e).1).elim
    · exact e
    · exact (hi (he j i e).2).elim
  constructor
  · by_contra! hn
    have hii := i.isLt
    have h₀ := congrArg Fin.val ((hall ⟨0,by omega⟩).symm.trans (hall ⟨1,by omega⟩))
    exact Nat.zero_ne_one h₀
  · constructor
    intro k
    rcases o k with ⟨j,(⟨l,_⟩|u|u)⟩
    · exact (ne_of_lt (Finset.mem_Ioi.mp l.property)) ((hall j).symm.trans (hall l))
    · exact hi (h ⟨i,.inr (.inl u)⟩)
    · have hu : 2*t i = 0 := h ⟨i,.inr (.inr u)⟩
      exact hi (by linarith)

end BMSZ.Analysis.Positive.ClassicalRoots
