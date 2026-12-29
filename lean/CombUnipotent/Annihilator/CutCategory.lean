import CombUnipotent.Annihilator.Series
import CombUnipotent.Annihilator.Regular

/-! # The full subcategory of Counting 3.27 and its simple span -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I : Type}

/-- A one-step filtration, including the precise map on the layer. -/
theorem singletonSeries {A : Type} [Ring A] [Algebra ℂ A] (X : I → Fibre A) (i : I) :
    Series (X i) X ⊤ [i] := by
  let layer : Factor (X i) (X i) ⊥ ⊤ := {
    stable _ _ := Submodule.mem_top
    q := Submodule.subtype ⊤
    surj v := ⟨⟨v,Submodule.mem_top⟩,rfl⟩
    kernel v := by rw [Submodule.mem_bot]; rfl
    action _ _ := rfl }
  exact Series.add (i := i) Series.nil bot_le layer

/-- The full subcategory is given by the object predicate. This
definition still works for arbitrary subsets of the dual Lie algebra. -/
def Flag.RepS (B : Flag D) (S : Set (Dual ℂ D.L)) (X : Fibre D.U) : Prop :=
  B.Rep X ∧ D.pbw.av X ⊆ S

namespace HighestLabels
variable (Y : HighestLabels B I) (S : Set (Dual ℂ D.L))

/-- The image of its complexified Grothendieck space, given by actual lists. -/
def KS : Submodule ℂ (KGroup I) :=
  Submodule.span ℂ {x | ∃ (X : Fibre D.U) (l : List I),
    B.RepS S X ∧ Series X Y.obj ⊤ l ∧ classOf l = x}

theorem object_iff {X : Fibre D.U} (hX : B.Rep X) {l : List I} (hl : Series X Y.obj ⊤ l) :
    B.RepS S X ↔ ∀ i ∈ l, D.pbw.av (Y.obj i) ⊆ S :=
  (and_iff_right hX).trans (D.pbw.series_iff hl S)

theorem KS_eq : Y.KS S = basal (irrBasis I) {i | D.pbw.av (Y.obj i) ⊆ S} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨X,l,hX,hl,rfl⟩
    exact (D.pbw.class_iff hl S).mpr hX.2
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact Submodule.subset_span ⟨_,_,⟨Y.belongs i,hi⟩,singletonSeries _ _,by simp [classOf]⟩

variable (P : Products T Y.obj) (c : Central R) (lam : B.Weight)

theorem tensor (f : T.F) : ∀ x ∈ Y.KS S, P.tensor f x ∈ Y.KS S := by
  rw [Y.KS_eq S]
  apply basis_stable
  intro i hi j hj
  rw [P.tensor_irr,classOf,counted,Nat.cast_ne_zero,← Nat.pos_iff_ne_zero,List.count_pos_iff] at hj
  exact (P.av_factor f i j hj).trans hi

def CohS : Submodule ℂ (Coh (P.system c.χ lam)) :=
  ⨅ q, (Y.KS S).comap (((P.system c.χ lam).block q).subtype.comp
    ((P.system c.χ lam).evaluation q))

theorem mem_CohS (x : Coh (P.system c.χ lam)) :
    x ∈ Y.CohS S P c lam ↔ ∀ q, x.val q ∈ Y.KS S := Submodule.mem_iInf _

theorem stable (w : (P.system c.χ lam).Invariant (Q.action lam)) (g : Q.stabilizer lam) :
    ∀ x ∈ Y.CohS S P c lam, RealTorus.Coherent.System.continuation w g x ∈ Y.CohS S P c lam := by
  intro x hx
  exact (Y.mem_CohS _ _ _ _ _).mpr fun q ↦ (Y.mem_CohS _ _ _ _ _).mp hx ((Q.action lam).act g⁻¹ q)

end HighestLabels
end BMSZ.Counting.Continuation.AV
