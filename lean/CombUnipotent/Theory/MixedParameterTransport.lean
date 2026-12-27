import CombUnipotent.Theory.MixedParameterCharts

/-! # Compatibility with the original charts and determinant characters -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

variable {D : LocalData} [LocalAssumptions D] {M : Models} (b : Catalog D M)
  (r : M.Registered D) (f : Key → Bool) (k : Key)
variable {S : Stage} {s : Kind} {z : Signs}

theorem include_position (u : Position (b.charts r) S s z) :
    Position (charts b r f) S s z := ⟨Or.inl u.valid,u.kind,u.sign⟩

theorem include_group (u : Position (b.charts r) S s z) :
    (include_position b r f u).group = u.group := by
  obtain ⟨h,rfl,rfl⟩ := u
  exact old_coords b r f h

theorem include_presentation {X : Smooth S} {i : M.A} (h : (b.charts r).Presents X i) :
    (charts b r f).Presents X i := by
  obtain ⟨a,ha,t,ht⟩ := h
  exact ⟨Or.inl a,ha,t,ht.trans (old_coords b r f a).symm⟩

def marked (c : ILS.MarkedCycle) : Stage := {stage b k (f k) with cycle := c}

theorem located (c : ILS.MarkedCycle) : Position (charts b r f) (marked b f k c) k.s k.z :=
  ⟨Or.inr ⟨k,rfl⟩,kind b k (f k),signs b k (f k)⟩

theorem located_group (c : ILS.MarkedCycle) :
    (located b r f k c).group = (b.shownAt r k.witness c).group := by
  rw [b.sameGroup]
  exact same_group b r f k

theorem every {P : ∀ S t w, Position (charts b r f) S t w → Prop}
    (a : ∀ {R t w} (u : Position (b.charts r) R t w), P _ _ _ (include_position b r f u))
    (d : ∀ i c, P _ _ _ (located b r f i c)) (u : Position (charts b r f) S s z) :
    P _ _ _ u := by
  obtain ⟨hu,hk,hz⟩ := u
  rcases hu with hu|⟨i,e⟩
  · exact a ⟨hu,hk,hz⟩
  change stage b i (f i) = background S at e
  have eq : S = marked b f i S.cycle := by rw [marked,e]
  generalize S.cycle = c at eq
  subst S
  have e₁ := (kind b i (f i)).symm.trans hk
  have e₂ := (signs b i (f i)).symm.trans hz
  cases e₁
  cases e₂
  exact d i c

/-- The two characters are attached to the real group. They are
unchanged when the orbit parameter changes at a fixed signature. -/
def row_characters (d : RowCharacters (b.charts r)) : RowCharacters (charts b r f) where
  det := d.det
  neg := d.neg
  id_det := d.id_det
  id_neg := d.id_neg
  zero_det := d.zero_det
  zero_neg := d.zero_neg
  square := d.square
  pull_det u := by
    apply every b r f _ _ u
    · intro R t w v h g
      rw [include_group]
      exact d.pull_det v h g
    · intro i c h g
      rw [located_group]
      exact d.pull_det (b.shownAt r i.witness c) h g
  pull_neg u := by
    apply every b r f _ _ u
    · intro R t w v h g
      rw [include_group]
      exact d.pull_neg v h g
    · intro i c h g
      rw [located_group]
      exact d.pull_neg (b.shownAt r i.witness c) h g

end BMSZ.Theory.MixedParameter
