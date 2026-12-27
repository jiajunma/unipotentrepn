import CombUnipotent.Analysis.IntegralThetaLayer

/-! # Descent of the target compact action through the source coinvariants -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module TensorProduct
open scoped Classical TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] {G H : Type*}
  {A M N : Type*} [AddCommGroup A] [Module R A] [Module S A] [SMulCommClass R S A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

/-- The target action preserves the source moment map and moves target
polynomials. The target factor of the vacuum character may be included. -/
structure TargetMove (R S H : Type*) [CommRing R] [CommRing S]
    {A : Type*} [AddCommGroup A] [Module R A] [Module S A] (a : G → A → A) where
  move : H → A →ₗ[R] A
  semi : ∀ h (s : S), ∃ s' : S, ∀ x : A, move h (s • x) = s' • move h x
  commute : ∀ h g x, move h (a g x) = a g (move h x)

variable {u : G → M →+ M} {I : Ideal R} {p : A ⊗[R] M →ₗ[S] N}
  {a : G → A → A} {t : H → N →+ N}

namespace TargetMove

variable (b : TargetMove R S H a)

def tensor (b : TargetMove R S H a) (M : Type*) [AddCommGroup M] [Module R M]
    (h : H) : A ⊗[R] M →+ A ⊗[R] M :=
  ((b.move h).rTensor M).toAddMonoidHom

omit [SMulCommClass R S A] in
theorem tensor_tmul (h : H) (x : A) (y : M) :
    b.tensor M h (x ⊗ₜ[R] y) = b.move h x ⊗ₜ[R] y := rfl

theorem tensor_semi (h : H) (s : S) :
    ∃ s' : S, ∀ z : A ⊗[R] M, b.tensor M h (s • z) = s' • b.tensor M h z := by
  obtain ⟨s',he⟩ := b.semi h s
  refine ⟨s',fun z ↦ ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul x y => rw [smul_tmul',tensor_tmul,he,tensor_tmul,smul_tmul']
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]

theorem stable (u : G → M →+ M) : Stable (b.tensor M) (diagonal R S a u) := by
  intro h z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g,x,y,rfl⟩ := hz
    rw [map_sub,tensor_tmul,tensor_tmul,b.commute]
    exact Submodule.subset_span ⟨g,b.move h x,y,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul s x _ hx =>
    obtain ⟨s',he⟩ := b.tensor_semi (M := M) h s
    rw [he]
    exact Submodule.smul_mem _ _ hx

def action (b : TargetMove R S H a) (u : G → M →+ M) : H → Theta R S a u →+ Theta R S a u :=
  (b.stable u).modulo

theorem action_tmul (u : G → M →+ M) (h : H) (x : A) (y : M) :
    b.action u h ((diagonal R S a u).mkQ (x ⊗ₜ[R] y)) =
      (diagonal R S a u).mkQ (b.move h x ⊗ₜ[R] y) := rfl

/-- Equivariance can be checked on pure tensors. -/
def Pairs (b : TargetMove R S H a) (p : A ⊗[R] M →ₗ[S] N) (t : H → N →+ N) : Prop :=
  ∀ h x y, t h (p (x ⊗ₜ[R] y)) = p (b.move h x ⊗ₜ[R] y)

theorem Pairs.stable {b : TargetMove R S H a} (e : b.Pairs p t) (I : Ideal R) (n : ℕ) :
    Stable t (Image.part p I n) :=
  Image.stable _ _ _ (fun h x ↦ b.move h x) e

theorem Pairs.lower {b : TargetMove R S H a} (e : b.Pairs p t) (I : Ideal R) (n : ℕ) :
    Stable (e.stable I n).restrict (Image.lower p I n) :=
  (e.stable I n).between (e.stable I (n+1))

theorem project_equivariant {b : TargetMove R S H a} (e : b.Pairs p t)
    (w : ThetaQuotient a u p) (hs : Preserves u I) (n : ℕ)
    (h : H) (z : Theta R S a (hs.action n)) :
    w.project hs n (b.action (hs.action n) h z) =
      (e.lower I n).modulo h (w.project hs n z) := by
  obtain ⟨z,rfl⟩ := (diagonal R S a (hs.action n)).mkQ_surjective z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    obtain ⟨y,rfl⟩ := (multiple _ I).mkQ_surjective y
    rw [action_tmul,ThetaQuotient.project_mk,ThetaQuotient.project_mk,
      Image.graded_mk,Image.graded_mk]
    apply congrArg (Image.lower p I n).mkQ
    apply Subtype.ext
    exact (e h x y.val).symm

end TargetMove

end BMSZ.Analysis.SectionTen.Moment
