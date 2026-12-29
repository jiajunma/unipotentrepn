import CombUnipotent.AC.ReesFamilyOnTerms
import CombUnipotent.AC.ReesOriginGrading
import CombUnipotent.AC.ReesJointSymbols
import CombUnipotent.AC.ReesLieNoetherian

/-! # Two-parameter comparison in the generated operator algebra
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open BMSZ.Orbit.Levi BMSZ.AC.Orbit Cycle Cayley.KS
open scoped Fibres
open Analysis.SectionTen.HarishChandra
open OrbitFibre
open scoped TensorProduct

universe w

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q)
variable {A M : Type} [Ring A] [Algebra ℂ A] [AddCommGroup M] [Module A M]
    (v : G →* Aˣ) (p q : End A M) (h : Commute p q)
    (a b : A) (ha : ∀ x : M, p x = a • x) (hb : ∀ x : M, q x = b • x)
    (D : Q.g →ₗ[ℂ] A)

include ha hb in
/-- S3 for a finite graded operator family. Compact types are bounded over
the two parameters. The compact lowering maps need only commute with the
second parameter. Both supports and all top layer representations use
the same action of the full cover. -/
theorem operator_comparison
    (hK : ClassicalCover s)
    (hi : Function.Injective p) (hj : Function.Injective q)
    (hp : ∀ r, Commute a r) (hq : ∀ r, Commute b r)
    (hl : ∀ x y, D x * D y - D y * D x = a * D (bracket x y))
    (he : ∀ g (x : Q.g),
      D ⟨(s.rep g).conj x.val,Q.conj_mem_g (s.compact g).1 x.prop⟩ * (v g : A) =
        (v g : A) * D x)
    (hk : ∀ c : Q.k, ∃ d : M → M,
      (∀ x, D ⟨c.val,(Q.mem_k.mp c.prop).1⟩ • x = p (d x)) ∧ ∀ x, d (q x) = q (d x))
    (hg : Algebra.adjoin ℂ
      (({a,b} : Set A) ∪ Set.range D ∪ Set.range fun g : G ↦ (v g : A)) = ⊤)
    [Module.Finite (lieAlgebraPart a b D) M]
    (hd : familyGrading a b D M) (hr : rationalDomain s v (ModuleCat.of A M))
    (ht : familyTypes a b v (ModuleCat.of A M)) :
    let σ := jointMap p q ℂ
    let u := jointUnits v p q
    ∃ ι : Affine.RingOf Q →ₐ[ℂ] jointAlgebra p q,
      (∀ l, ι (Affine.coordinate Q l) = σ (D (HC.direction Q l))) ∧
      (∀ g r, ι (Affine.action s g r) =
        (u g : jointAlgebra p q) * ι r * (↑(u g)⁻¹ : jointAlgebra p q)) ∧
      Algebra.adjoin ℂ (Set.range ι ∪ Set.range fun g : G ↦ (u g : jointAlgebra p q)) = ⊤ ∧
      ∃ (hx : killed σ.toRingHom (finalFibre p q h)) (hy : killed σ.toRingHom (finalFibre q p h.symm)),
      let X := atZero σ.toRingHom (joint_onto p q (k := ℂ)) _ hx
      let Y := atZero σ.toRingHom (joint_onto p q (k := ℂ)) _ hy
      withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V)) X ∧
      withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V)) Y ∧
      points ι X = points ι Y ∧
      sameClass.{w} (withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V))) X Y ∧
      sameClass.{w} (withinSet ι (rationalDomain s u) (points ι X)) X Y ∧
      symbolSupport ι X = symbolSupport ι Y ∧
      ∀ xs : DualPart, symbolSupport ι X ⊆ shapeClosure Q xs →
        ∃ z : KGroup s xs, realizes s ι u xs X z ∧ realizes s ι u xs Y z := by
  haveI : IsNoetherian A M :=
    finite_family_noetherian a b D hp hq (fun x y ↦ ⟨bracket x y,hl x y⟩) M
  obtain ⟨ι,hι,hc,hs⟩ := joint_symbols s v p q h a b ha hb D hl he hk hg
  have hz := joint_origin p q (k := ℂ)
  have hg' := origin_grading (jointMap p q ℂ) (joint_onto p q) p q a b ha hb D ι hz hι hd
  exact ⟨ι,hι,hc,hs,family_on_terms.{w} s (jointMap p q ℂ) (joint_onto p q)
    v (jointUnits v p q) (fun _ ↦ rfl) p q h hi hj hr ι hc hz (joint_correction p q)
    a b ha hb hs hK ht hg'⟩

end BMSZ.AC.Rees
