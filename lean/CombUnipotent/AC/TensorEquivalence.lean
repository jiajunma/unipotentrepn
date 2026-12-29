import CombUnipotent.AC.TensorCoefficient

/-! # The graded tensor product with half-weighted polynomials -/

noncomputable section
namespace BMSZ.AC.TensorSymbol
open Module TensorProduct Analysis.SectionTen.Moment Fock
open scoped Classical TensorProduct

variable {V X Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
  {ι W : Type} [AddCommGroup W] [Module ℂ W] [Algebra (Poly W) (Pol ι)]
  (F : Layers V X)

variable (B : Raising F (TensorProduct.mk ℂ (Pol ι) X) W)

def forward : Pol ι ⊗[ℂ] F.Gr →ₗ[ℂ] B.layers.Gr := TensorProduct.lift B.pair

theorem forward_inverse :
    (forward F B).comp (inverse F B) = LinearMap.id := by
  apply term_ext (F := B.layers)
  rintro n ⟨z,hz⟩
  change z ∈ level F (TensorProduct.mk ℂ (Pol ι) X) n at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨d,m,p,x,hm,rfl⟩ := hz
    rcases hm.eq_or_lt with hn|hn
    · subst n
      change forward F B (inverse F B (B.layers.term (d/2+m) (B.pure p x))) = _
      rw [← B.pair_term,inverse_pair]
      exact B.pair_term p x
    cases n with
    | zero => omega
    | succ n =>
      rw [B.layers.term_zero n _ _]
      · rw [map_zero,map_zero]
      exact slot_mem F _ p x (show d/2 + m ≤ n by omega)
  | zero =>
    change (forward F B).comp (inverse F B) (B.layers.term n 0) =
      LinearMap.id (B.layers.term n 0)
    rw [map_zero,map_zero,map_zero]
  | add x y hx hy h₁ h₂ =>
    let a : B.layers.space n := ⟨x,hx⟩
    let b : B.layers.space n := ⟨y,hy⟩
    change (forward F B).comp (inverse F B) (B.layers.term n (a+b)) =
      LinearMap.id (B.layers.term n (a+b))
    rw [map_add,map_add,h₁,h₂,map_add]
  | smul c x hx h =>
    let a : B.layers.space n := ⟨x,hx⟩
    change (forward F B).comp (inverse F B) (B.layers.term n (c • a)) =
      LinearMap.id (B.layers.term n (c • a))
    rw [map_smul,map_smul,h,map_smul]

theorem inverse_forward :
    (inverse F B).comp (forward F B) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul p x => exact inverse_pair F B p x
  | add u v hu hv => rw [map_add,hu,hv,map_add]

def equiv : Pol ι ⊗[ℂ] F.Gr ≃ₗ[ℂ] B.layers.Gr :=
  LinearEquiv.ofLinearMap (forward F B) (inverse F B) (forward_inverse F B) (inverse_forward F B)

theorem equiv_apply (p : Pol ι) (z : F.Gr) :
    equiv F B (p ⊗ₜ[ℂ] z) = B.pair p z := rfl

theorem equiv_pure {d m : ℕ} (p : Slot ι d) (x : F.space m) :
    equiv F B (p.val ⊗ₜ[ℂ] F.term m x) = B.layers.term (d/2+m) (B.pure p x) :=
  B.pair_term p x

theorem equiv_target (i : Coordinate W) (p : Pol ι) (z : F.Gr) :
    B.layers.symbol i (equiv F B (p ⊗ₜ[ℂ] z)) =
      equiv F B ((MvPolynomial.X (R := ℂ) i • p) ⊗ₜ[ℂ] z) :=
  (B.target i p z).symm

end BMSZ.AC.TensorSymbol
