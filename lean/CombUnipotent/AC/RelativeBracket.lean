import CombUnipotent.AC.RelativePair

/-! # The bracket is compact and acts trivially on compact coinvariants -/

noncomputable section
namespace BMSZ.AC.Relative
open Module TensorProduct Representation
open Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q}

theorem compact_bracket (B D : Q.p) :
    (bracket (axis Q B) (axis Q D)).val ∈ Q.k := by
  apply Q.mem_k.mpr
  refine ⟨(bracket (axis Q B) (axis Q D)).prop,?_⟩
  apply LinearMap.ext
  intro x
  change Q.S (B.val (D.val (Q.S x)) - D.val (B.val (Q.S x))) =
    B.val (D.val x) - D.val (B.val x)
  rw [map_sub,B.prop.2,D.prop.2,D.prop.2,B.prop.2,Q.S_sq,map_neg,map_neg,neg_neg,neg_neg]

variable (M : HC s X) (N : HC s Y)

theorem diagonal_lie (a b : Q.g) (u : X ⊗[ℂ] Y) :
    diagonal M N a (diagonal M N b u) - diagonal M N b (diagonal M N a u) =
      diagonal M N (bracket a b) u := by
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [diagonal_apply,map_add,M.lie,N.lie,LinearMap.sub_apply,
      Module.End.mul_apply,sub_tmul,tmul_sub]
    abel
  | add x y hx hy =>
    rw [map_add,map_add,map_add,map_add,map_add,← hx,← hy]
    abel

variable [FiniteDimensional ℂ V]

theorem compact_zero (hs : ClassicalCover s) (a : Q.k) (u : X ⊗[ℂ] Y) :
    Coinvariants.mk (pair M N).coeff
      (diagonal M N ⟨a.val,(Q.mem_k.mp a.prop).1⟩ u) = 0 := by
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    rw [diagonal_apply,map_add]
    let f := (TensorProduct.mk ℂ X Y).compr₂ (Coinvariants.mk (pair M N).coeff)
    have h (g : G) (x : X) (y : Y) : f (M.K g x) (N.K g y) = f x y :=
      Coinvariants.mk_self_apply (pair M N).coeff g (x ⊗ₜ[ℂ] y)
    exact M.compact_balance N hs f h a x y
  | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]

/-- The actual relative complex of the two modules of the pair. -/
theorem chain (hs : ClassicalCover s) (x : (pair M N).C₂) :
    (pair M N).d₁ ((pair M N).d₂ x) = 0 := by
  apply (pair M N).chain_of_commutator _ x
  intro B D u
  change Coinvariants.mk (pair M N).coeff
    (diagonal M N (axis Q B) (diagonal M N (axis Q D) u) -
      diagonal M N (axis Q D) (diagonal M N (axis Q B) u)) = 0
  rw [diagonal_lie]
  exact compact_zero M N hs ⟨_,compact_bracket B D⟩ u

end BMSZ.AC.Relative
