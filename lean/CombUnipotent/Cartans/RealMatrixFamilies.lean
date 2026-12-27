import CombUnipotent.Cartans.RealMatrixLinear
import CombUnipotent.Cartans.RealMatrixWedge

/-! # Real conjugacy of the full parameter families in the original classical space -/

noncomputable section

namespace BMSZ.Counting.RealMatrix
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines RealTorus FormData CartanB.Langlands
open CartanB (realIncl)
attribute [local instance] oddDecidable
variable {t s r : ℕ} {A : Type} [DecidableEq A] [Fintype A]

def mapsLines (f : OddMap t s r A) (x y : SignedPerm (Axis t s r A)) : Prop :=
  ∀ i, ∃ c : ℂ, c ≠ 0 ∧ f (letter (inl (onLines x i))) = c • letter (inl (onLines y i))

theorem mapsLines_iff {pos : Bool} (f : OddMap t s r A)
    (hf : SO pos f) (hn : normal f) (x y : SignedPerm (Axis t s r A)) :
    mapsLines f x y ↔ transports (matrixOf f) x y := by
  constructor
  · intro h i
    obtain ⟨c,hc,he⟩ := h i
    rw [matrixOf_entry]
    change f (letter _) _ ≠ _
    rw [he]
    simp [letter_apply,hc]
  · obtain ⟨⟨g,z⟩,hm,_⟩ := (odd_normalizer _ _).mp
      ⟨(so_iff pos f).mp hf,(normal_iff f).mp hn⟩
    rw [hm,transports_iff]
    rintro rfl i
    refine ⟨z.val (onLines x i),left_ne_zero_of_mul_eq_one (z.property.1 _),?_⟩
    funext j
    rw [letter,← matrixOf_entry,hm,map_mul]
    rcases j with j|j
    · change matrix (onLines (realIncl g)) z.val (onLines x i) j = _
      simp [matrix_apply,letter_apply,eq_comm]
    · change (0 : ℂ) = _
      simp [letter_apply]

variable {B G : Type} {e : B ⊕ G ≃ Axis t s r A} {d : ChoiceOfRoots t s r A}

/-- The exact equivalence relation using linear isometries of determinant one
on the classical space, with the full family of torus characters. -/
def equivalent (pos : Bool) (x y : Parameter e d) : Prop :=
  ∃ f : OddMap t s r A, SO pos f ∧ normal f ∧ mapsLines f x.chart y.chart ∧
    ∀ ν u v, maps f u v → y.family.atWeight ν u = x.family.atWeight ν v

theorem point_iff (pos : Bool) (hd : Covariant d) (x y : Parameter e d) :
    point y = point x ↔ equivalent pos x y := by
  rw [matrix_conjugacy (if pos then 1 else -1) hd]
  constructor
  · rintro ⟨M,hr,hn,he,hγ⟩
    obtain ⟨h,hM⟩ := (odd_group pos M).mp hr
    let f := action M h
    have hs : SO pos f := ⟨action_det M h,hM⟩
    have hm : matrixOf f = M := matrixOf_action M h
    have hc : normal f := (normal_iff f).mpr (by rw [hm]; exact hn)
    refine ⟨f,hs,hc,(mapsLines_iff f hs hc _ _).mpr ?_,fun ν u v huv ↦ hγ ν u v ?_⟩
    · rw [hm]
      exact he
    · rw [← hm]
      exact (maps_iff f u v).mp huv
  · rintro ⟨f,hs,hn,he,hγ⟩
    exact ⟨matrixOf f,(so_iff pos f).mp hs,(normal_iff f).mp hn,
      (mapsLines_iff f hs hn _ _).mp he,fun ν u v huv ↦ hγ ν u v ((maps_iff f u v).mpr huv)⟩

end BMSZ.Counting.RealMatrix
