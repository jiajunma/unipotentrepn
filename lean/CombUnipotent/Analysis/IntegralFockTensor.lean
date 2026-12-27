import CombUnipotent.Analysis.IntegralThetaGraded

/-! # The balanced tensor descent in Lemma 8.4 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module TensorProduct
open scoped Classical TensorProduct

variable {V W X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {F : Layers V X} {T : Layers W Y}
  {A : Type*} [AddCommGroup A] [Module ℂ A] [Module (Poly V) A] [Module (Poly W) A]
  [SMulCommClass (Poly V) (Poly W) A]
  {K L : Type*} {a : K → A → A} {u : K → F.Gr →+ F.Gr}
  {b : TargetMove (Poly V) (Poly W) L a} {t : L → T.Gr →+ T.Gr}

structure Balanced (F : Layers V X) (T : Layers W Y) (A : Type*) [AddCommGroup A] [Module ℂ A]
    [Module (Poly V) A] [Module (Poly W) A] where
  pair : A →ₗ[ℂ] F.Gr →ₗ[ℂ] T.Gr
  srcScalar : ∀ (c : ℂ) (p : A), (MvPolynomial.C c : Poly V) • p = c • p
  tgtScalar : ∀ (c : ℂ) (p : A), (MvPolynomial.C c : Poly W) • p = c • p
  source : ∀ (i : Coordinate V) p x, pair (MvPolynomial.X (R := ℂ) i • p) x = pair p (F.symbol i x)
  target : ∀ (i : Coordinate W) p x, pair (MvPolynomial.X (R := ℂ) i • p) x = T.symbol i (pair p x)

namespace Balanced
variable (B : Balanced F T A)

omit [SMulCommClass (Poly V) (Poly W) A] in
theorem balance (r : Poly V) (p : A) (x : F.Gr) :
    B.pair (r • p) x = B.pair p (r • x) := by
  induction r using MvPolynomial.induction_on generalizing p x with
  | C c => rw [B.srcScalar,F.smul_eq,Symbol.scalar,map_smul,LinearMap.smul_apply]; exact (map_smul _ _ _).symm
  | add p q hp hq => rw [add_smul,add_smul,map_add,LinearMap.add_apply,hp,hq,map_add]
  | mul_X r i hp =>
    rw [mul_smul,hp,B.source,← F.X_smul,mul_comm r,mul_smul]

omit [SMulCommClass (Poly V) (Poly W) A] in
theorem linear (r : Poly W) (p : A) (x : F.Gr) :
    B.pair (r • p) x = r • B.pair p x := by
  induction r using MvPolynomial.induction_on generalizing p with
  | C c => rw [B.tgtScalar,T.smul_eq,Symbol.scalar,map_smul,LinearMap.smul_apply]; rfl
  | add p q hp hq => rw [add_smul,add_smul,map_add,LinearMap.add_apply,hp,hq]
  | mul_X p i hp => rw [mul_smul,hp,B.target,mul_smul,T.X_smul]

def add : A ⊗[Poly V] F.Gr →+ T.Gr :=
  TensorProduct.liftAddHom
    (LinearMap.toAddMonoidHom'.comp B.pair.toAddMonoidHom) B.balance

omit [SMulCommClass (Poly V) (Poly W) A] in
theorem add_tmul (p : A) (x : F.Gr) : B.add (p ⊗ₜ[Poly V] x) = B.pair p x := rfl

def tensor : A ⊗[Poly V] F.Gr →ₗ[Poly W] T.Gr where
  __ := B.add
  map_smul' r z := by
    change B.add (r • z) = r • B.add z
    induction z using TensorProduct.inductionOn with
    | tmul p x => rw [smul_tmul',B.add_tmul,B.add_tmul,B.linear]
    | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]

theorem tensor_tmul (p : A) (x : F.Gr) : B.tensor (p ⊗ₜ[Poly V] x) = B.pair p x := rfl

variable (h : ∀ k p x, B.pair (a k p) (u k x) = B.pair p x)

def descend (h : ∀ k p x, B.pair (a k p) (u k x) = B.pair p x) :
    Theta (Poly V) (Poly W) a u →ₗ[Poly W] T.Gr :=
  (diagonal (Poly V) (Poly W) a u).liftQ B.tensor (diagonal_le h)

include h in
theorem descend_tmul (p : A) (x : F.Gr) :
    B.descend h ((diagonal (Poly V) (Poly W) a u).mkQ (p ⊗ₜ[Poly V] x)) = B.pair p x := rfl

include h in
theorem equivariant (ht : ∀ l p x, B.pair (b.move l p) x = t l (B.pair p x))
    (l : L) (z : Theta (Poly V) (Poly W) a u) :
    B.descend h (b.action u l z) = t l (B.descend h z) := by
  obtain ⟨w,rfl⟩ := (diagonal (Poly V) (Poly W) a u).mkQ_surjective z
  induction w using TensorProduct.inductionOn with
  | tmul p x => rw [TargetMove.action_tmul,B.descend_tmul h,B.descend_tmul h,ht]
  | add x y hx hy => simp only [map_add,hx,hy]

end Balanced
end BMSZ.Analysis.SectionTen.Moment.Fock
