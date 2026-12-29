import CombUnipotent.AC.ReesOperatorSymbols
import CombUnipotent.AC.ReesJointLowering

/-! # The coordinate algebra on the common operator quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Affine MvPolynomial
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q)
variable {A M : Type} [Ring A] [Algebra ℂ A] [AddCommGroup M] [Module A M]
    (v : G →* Aˣ) (p q : End A M) (h : Commute p q)
    (a b : A) (ha : ∀ x : M, p x = a • x) (hb : ∀ x : M, q x = b • x)
    (D : Q.g →ₗ[ℂ] A) [FiniteDimensional ℂ V]

/-- Keep the action of each element of the cover in the common quotient. -/
def jointUnits : G →* (jointAlgebra p q)ˣ :=
  (Units.map (jointMap p q ℂ).toMonoidHom).comp v

include h ha hb in
theorem joint_symbols
    (hl : ∀ x y, D x * D y - D y * D x = a * D (bracket x y))
    (he : ∀ g (x : Q.g),
      D ⟨(s.rep g).conj x.val,Q.conj_mem_g (s.compact g).1 x.prop⟩ * (v g : A) =
        (v g : A) * D x)
    (hk : ∀ c : Q.k, ∃ d : M → M,
      (∀ x, D ⟨c.val,(Q.mem_k.mp c.prop).1⟩ • x = p (d x)) ∧ ∀ x, d (q x) = q (d x))
    (hg : Algebra.adjoin ℂ
      (({a,b} : Set A) ∪ Set.range D ∪ Set.range fun g : G ↦ (v g : A)) = ⊤) :
    let σ := jointMap p q ℂ
    let u := jointUnits v p q
    ∃ ι : Affine.RingOf Q →ₐ[ℂ] jointAlgebra p q,
      (∀ l, ι (Affine.coordinate Q l) = σ (D (HC.direction Q l))) ∧
      (∀ g r, ι (Affine.action s g r) = (u g : jointAlgebra p q) * ι r * (↑(u g)⁻¹ : jointAlgebra p q)) ∧
      Algebra.adjoin ℂ (Set.range ι ∪ Set.range fun g : G ↦ (u g : jointAlgebra p q)) = ⊤ := by
  obtain ⟨hz,hw⟩ := joint_parameters p q (k := ℂ) h a b ha hb
  refine operator_symbols s (jointMap p q ℂ) (joint_onto p q) v (jointUnits v p q)
    (fun _ ↦ rfl) a b D hz hw hl he ?_ hg
  intro c
  obtain ⟨d,hx,hd⟩ := hk c
  exact joint_lowering p q _ d hx hd

end BMSZ.AC.Rees
