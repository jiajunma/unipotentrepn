import CombUnipotent.Theory.PrincipalExclusion
import CombUnipotent.Theory.InductionFamily
import CombUnipotent.Theory.PrincipalSplit

/-! # Support of the connected inductions from a family of normalized sections -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open CharacterSpace

namespace CharacterSpace.Reading
variable {D : LocalData} [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {T : Tower} {s : Kind} {z : Signs}
    {G : Type} [Group G] {W : CharacterSpace G} {I : Type} {X : Action G}
    {C : Charts T} {xs : DualPart} {h : DualOrbit xs (root s)} {L : A.Linear}
    (r : Reading T s z W) (b : W.Block I) (p : Set I)

/-- W statement only about branching for *irreducibles* of the full
group. Projection may kill a character. No assertion on induction is
built into this condition. -/
def Restricts (C : Charts T) (xs : DualPart) : Prop :=
  ∀ y : C.Unip xs s z, ∃ w : I →₀ ℂ,
    r.trace (T.rep s z y.val) = b.expand w ∧ ∀ i, i ∉ p → w i = 0

omit hNormalizedCenter hInducedSupport hCharacterIndependent hCharacterAdditive in
theorem restricts_of_branching (rel : C.Unip xs s z → p → Prop)
    (branch : ∀ y : C.Unip xs s z, Branching b (Function.Embedding.subtype (· ∈ p))
      rel y (r.trace (T.rep s z y.val))) : r.Restricts b p C xs := by
  intro y
  obtain ⟨w,e,h⟩ := branch y
  refine ⟨w,e,fun i hi ↦ ?_⟩
  rw [h,ite_eq_right]
  rintro ⟨j,_,rfl⟩
  exact hi j.property

theorem support_of_sections (ha : W ∈ D.characters G)
    (Q : ParabolicFamily D C h z L) (hq : Q.Registered)
    (t : L.model.U × C.Residual xs s z)
    (br : r.Restricts b p C xs)
    (eval : r.trace (T.rep s z (Q.ind t)) = W.trace X)
    {w : I →₀ ℕ} (occ : W.Filtration b.π X w) :
    ∀ i ∈ w.support, i ∈ p := by
  have br' : r.Restricts b p C Q.S.rows := by rwa [Q.rows]
  intro i hi
  by_contra hn
  refine Finsupp.mem_support_iff.mp hi
    (r.excludes ha Q.block (Q.cw t) (Q.tested hq t) eval occ i ?_)
  intro y
  obtain ⟨m,e,f⟩ := br' y
  exact (r.coefficient b ha e i).trans (f i hn)

end CharacterSpace.Reading

end BMSZ.Theory
