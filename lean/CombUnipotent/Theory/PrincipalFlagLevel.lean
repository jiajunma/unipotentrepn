import CombUnipotent.Theory.PrincipalFlagDiagonal

/-! # The complete isotropic flag, independently of the painting -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n r : ℕ} {b : DualPart}
variable {D : Model C G} {F : Frame C n} {e : Fin n ≃ Slots b}
open FineMatrix (toCoord)

def cut (e : Fin n ≃ Slots b) (j : Slots b) : Submodule ℂ (Coord n) where
  carrier := {x | ∀ i, slot j < slot (e i) → x i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hx hy i hi ↦ (congrArg₂ (· + ·) (hx i hi) (hy i hi)).trans (add_zero _)
  smul_mem' := fun c _ hx i hi ↦ (congrArg (c • ·) (hx i hi)).trans (smul_zero _)

def level (F : Frame C n) (e : Fin n ≃ Slots b) (j : Slots b) : Submodule ℂ V :=
  (cut e j).map F.inl

theorem contains (F : Frame C n) (e : Fin n ≃ Slots b) (i : Fin n) :
    F.inl (Pi.single i 1) ∈ level F e (e i) := by
  refine ⟨Pi.single i 1,?_,rfl⟩
  intro k hk
  exact Pi.single_eq_of_ne (fun he ↦ hk.ne (congrArg (fun t ↦ slot (e t)) he.symm)) _

theorem level_le (F : Frame C n) (e : Fin n ≃ Slots b) {i j : Slots b} (h : slot i ≤ slot j) :
    level F e i ≤ level F e j :=
  Submodule.map_mono fun _ hx k hk ↦ hx k (lt_of_le_of_lt h hk)

theorem isotropic (F : Frame C n) (e : Fin n ≃ Slots b) {i j : Slots b}
    {v w : V} (hv : v ∈ level F e i) (hw : w ∈ level F e j) : C.B v w = 0 := by
  obtain ⟨x,_,rfl⟩ := hv
  obtain ⟨y,_,rfl⟩ := hw
  exact F.isotropic x y

def Preserves (D : Model C G) (F : Frame C n) (e : Fin n ≃ Slots b) (g : G) : Prop :=
  ∀ j, ∀ v ∈ level F e j, (D.act g).val v ∈ level F e j

theorem preserves (g : minimal D F e) : Preserves D F e g.val := by
  rintro i _ ⟨x,hx,rfl⟩
  refine ⟨toCoord e (entry g) *ᵥ x,?_,
    (D.levi_restricts F e (inclusion D F e g) x).symm⟩
  intro j hj
  change (∑ k, (entry g (e j) (e k) : ℂ) * x k) = 0
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge (slot i) (slot (e k)) with hk|hk
  · rw [hx k hk,mul_zero]
  rw [entry_upper g (lt_of_le_of_lt hk hj),Complex.ofReal_zero,zero_mul]

end BMSZ.Theory.PrincipalFlag
