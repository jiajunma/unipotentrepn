import CombUnipotent.Analysis.CompactVacuumCriterion

/-! # The doubled orthogonal case and the two signs on the metaplectic kernel -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {G H : Type*} [Group G] [Group H]
  {S T : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {A : Defining S t} {X : Defining T r}


namespace Fock

variable {U R : Signature}

theorem matching_ambient (a : ActualExtension.Ambient T U R)
    (ht : T.kind = S.kind.dual) (hu : U.kind = S.kind.dual) : Matching R S := by
  apply Matching.symm
  rcases a.kinds with ⟨hr,hor,_⟩|⟨he,_⟩
  · have h : S.kind = .C ∨ S.kind = .M := by
      unfold ActualExtension.orth at hor
      cases he : S.kind <;> simp_all [Kind.dual]
    have hv := T.valid
    have hw := U.valid
    have hx := R.valid
    have h' : R.kind = .D := by
      rcases hr with hr|hr
      · rcases h with he|he <;>
          simp only [hr,ht,hu,he,Kind.dual,Valid,a.left,a.right] at hv hw hx ⊢ <;> omega
      exact hr
    rcases h with he|he
    · exact Or.inl (by rw [h',he]; rfl)
    exact Or.inr (Or.inl ⟨he,h'⟩)
  · exact Or.inl (he.trans ht)

theorem even_minus_one (e : ℤ) (he : e % 2 = 0) : (-1:ℂ) ^ e = 1 := by
  rw [show e = 2 * (e / 2) by omega,zpow_mul,show (-1:ℂ) ^ (2 : ℤ) = 1 by norm_num,one_zpow]

theorem metaplectic_sign (hm : S.kind = .M) (ht : T.kind = .B ∨ T.kind = .D)
    (a : CompactLine A) {z} (hz : A.data.rep z = 1) (hn : z ≠ 1) :
    a.value z ^ exponent S.kind (imbalance T) = (if T.kind = .B then -1 else 1) ∧
    a.value z ^ (-exponent S.kind (imbalance T)) = (if T.kind = .B then -1 else 1) := by
  have hv := T.valid
  rw [a.deck hm hz hn,hm,exponent,imbalance]
  rcases ht with h|h
  · simp only [h,Valid,ite_true] at hv ⊢
    exact ⟨odd_minus_one _ (by omega),odd_minus_one _ (by omega)⟩
  simp only [h,Valid,reduceCtorEq,ite_false] at hv ⊢
  exact ⟨even_minus_one _ (by omega),even_minus_one _ (by omega)⟩

end Fock

section Native
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} [TopologicalSpace G]

def Standard.matrix (p : Polar.Lie.Matched C S) (M : C.MatrixModel G) (h : S.kind ≠ .M) :
    Standard (Defining.ofMatrix M S p.fits) where
  matched := p
  onto := M.rep.surjective
  faithful _ := M.rep.injective
  mp e := (h e).elim

variable [TopologicalSpace H]
def Standard.projection (p : Polar.Lie.Matched C S) (M : C.MatrixModel G)
    (π : H →* G) (hs : Function.Surjective π) (hi : S.kind ≠ .M → Function.Injective π)
    (e : ∀ x, (fun i ↦ |t x i|) = M.coord S p.fits (π x))
    (d : S.kind = .M → CompactLine.Metaplectic (Defining.ofProjection M S p.fits π t e)) :
    Standard (Defining.ofProjection M S p.fits π t e) where
  matched := p
  onto := M.rep.surjective.comp hs
  faithful h := M.rep.injective.comp (hi h)
  mp := d

end Native
end BMSZ.Analysis.Symplectic.Two
