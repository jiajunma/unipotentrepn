import CombUnipotent.Specht.ShapeRigidity
import CombUnipotent.CountingProof.CartanCharacter

/-! # Ferrers support for the two copies of a row word in type D -/

noncomputable section

namespace BMSZ.Counting.Diagonal
open Equiv SignedPerm Paired OAI.Saxl Finset
open scoped Classical
variable {n : ℕ} {P : YoungDiagram} (t : Tableau n P)

abbrev Letters (n : ℕ) := Doubled (Fin n)
abbrev Frames (n : ℕ) := Perm (Letters n)

def row (a : Letters n) : ℕ := (t a.1).val.1

def painted (s : Frames n) (a : Letters n) : (ℕ × ℕ) × Bool :=
  ((row t (s a),(t a.1).val.2),a.2)

theorem painted_id (a : Letters n) : painted t 1 a = ((t a.1).val,a.2) := rfl

theorem id_injective : Function.Injective (painted t 1) := by
  intro x y he
  rw [painted_id,painted_id] at he
  exact Prod.ext (t.injective (Subtype.ext (Prod.mk.inj he).1)) (Prod.mk.inj he).2

theorem id_mem (x : (ℕ × ℕ) × Bool) : x ∈ univ.image (painted t 1) ↔ x.1 ∈ P := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact (t a.1).prop
  · intro h
    refine mem_image.mpr ⟨(t.symm ⟨x.1,h⟩,x.2),mem_univ _,?_⟩
    simp [painted_id]

/-- No collisions within columns in either half force the two halves
separately to have the original support. The separating functional
is the one used in the OpenAI Specht shape rigidity proof. -/
theorem support (s : Frames n) (h : Function.Injective (painted t s)) :
    univ.image (painted t s) = univ.image (painted t 1) := by
  let w (x : (ℕ × ℕ) × Bool) : ℤ := 2 * (P.colLen x.1.2 : ℤ) - 2 * x.1.1 - 1
  apply finset_eq_of_signed_sum _ _ w
  · intro x hx
    have hm := YoungDiagram.mem_iff_lt_colLen.mp ((id_mem t x).mp hx)
    change x.1.1 < P.colLen x.1.2 at hm
    dsimp [w]
    omega
  · intro x hx
    have hm : ¬ x.1.1 < P.colLen x.1.2 := mt YoungDiagram.mem_iff_lt_colLen.mpr
      (mt (id_mem t x).mpr hx)
    dsimp [w]
    omega
  rw [sum_image h.injOn,sum_image (id_injective t).injOn]
  simp only [w,painted,sum_sub_distrib,← mul_sum,Perm.one_apply]
  rw [Equiv.sum_comp s (fun a ↦ (row t a : ℤ))]

theorem recover (s : Frames n) (h : Function.Injective (painted t s)) (b : Bool) :
    ∃ p : columnGroup t, ∀ i, row t (s (i,b)) = (t (p.val i)).val.1 := by
  have hm (i : Fin n) : (painted t s (i,b)).1 ∈ P := by
    rw [← id_mem t,← support t s h]
    exact mem_image_of_mem _ (mem_univ _)
  let f (i : Fin n) := t.symm ⟨(painted t s (i,b)).1,hm i⟩
  have he (i) : (t (f i)).val = (painted t s (i,b)).1 := by simp [f]
  have hi : Function.Injective f := by
    intro i j hij
    have hc : (painted t s (i,b)).1 = (painted t s (j,b)).1 := by rw [← he,← he,hij]
    exact congrArg Prod.fst (h (show painted t s (i,b) = painted t s (j,b) from Prod.ext hc rfl))
  exact ⟨⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),
    fun i ↦ by have e := congrArg Prod.snd (he i); exact e⟩,
    fun i ↦ by have e := congrArg Prod.fst (he i).symm; exact e⟩

end BMSZ.Counting.Diagonal
