import CombUnipotent.Cartans.RealFrameQSupport

/-! # Actual subgroups realizing each shape and their uniqueness up to real conjugacy -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module RealMatrix Regular Standard
open Cartans Diagonal
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p q n t s r u : ℕ}
  {U U' : Subgroup (V ≃ₗ[ℂ] V)} {G : Type} [Fintype G]

theorem InC.exists_at (d : InC C p q) (x : CShape u G p q) :
    ∃ U, IsCartan C U ∧ Nonempty (AtC C U x) := by
  apply ((Chart.quatSympl x.pairs x.s x.r).occurs d.he d.hd).mpr
  refine d.hs.trans ?_
  have h := x.pos
  have k := x.neg
  refine Eq.trans ?_ (Signs.qsp_signature x.pairs x.s x.r).symm
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem InD.exists_at (d : InD C (2*u+Fintype.card G)) (x : DShape u G) :
    ∃ U, IsCartan C U ∧ Nonempty (AtD C U x) := by
  apply ((Chart.quatOrth x.pairs x.k).occurs d.he d.hd).mpr
  exact d.hs.trans ((Prod.ext x.total.symm x.total.symm).trans
    (Signs.qso_signature x.pairs x.k).symm)

def InC.place (d : InC C p q) (x : CShape u G p q) : Σ U, AtC C U x :=
  Classical.choice (by obtain ⟨U,_,⟨a⟩⟩ := d.exists_at x; exact ⟨U,a⟩)

def InD.place (d : InD C (2*u+Fintype.card G)) (x : DShape u G) : Σ U, AtD C U x :=
  Classical.choice (by obtain ⟨U,_,⟨a⟩⟩ := d.exists_at x; exact ⟨U,a⟩)

theorem unique_C {x y : CShape u G p q} (a : AtC C U x) (b : AtC C U' y) :
    Regular.Orth C U U' ↔ x = y := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨h,k,l,_⟩ := a.unique_shape b (fun _ ↦ a.he) hf
    exact CShape.ext h k l
  · rintro rfl
    exact a.conjugate b

theorem unique_D {x y : DShape u G} (a : AtD C U x) (b : AtD C U' y) :
    Regular.Orth C U U' ↔ x = y := by
  constructor
  · rintro ⟨f,hf⟩
    have hd : C.d = -1 := a.hd
    obtain ⟨h,k,_,_⟩ := a.unique_shape b (fun h ↦ by rw [hd] at h; norm_num at h) hf
    exact DShape.ext h k
  · rintro rfl
    exact a.conjugate b

end BMSZ.Counting.CartanQ.Langlands
