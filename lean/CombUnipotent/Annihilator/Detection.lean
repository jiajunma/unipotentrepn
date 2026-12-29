import CombUnipotent.Annihilator.DoubleVariety
import CombUnipotent.Annihilator.Numerator
import CombUnipotent.Annihilator.PairingExtension

/-! # The integral action and detection on the two-sided span -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

section
open Flag.Roots Relation

/-- The downset for the union of two actions is stable under both. -/
theorem both_preserve {G H V I : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (σ : Representation ℂ H V) (b : Basis I ℂ V) (i : I) :
    let S := basal b {j | both ρ σ b i j}
    Preserves ρ S ∧ Preserves σ S ∧ b i ∈ S := by
  refine ⟨fun g ↦ ?_,fun g ↦ ?_,basic b (i := i) ReflTransGen.refl⟩
  · apply basis_stable
    exact fun _ h _ e ↦ ReflTransGen.tail h (Or.inl ⟨g,e⟩)
  apply basis_stable
  exact fun _ h _ e ↦ ReflTransGen.tail h (Or.inr ⟨g,e⟩)

end

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]

open Flag.Roots

theorem double_stable (u : R.weyl) :
    Preserves (E := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.doubleSpan P c lam u) := by
  have h := both_preserve (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action
    (rightAction P c lam) (Z.irreducible P c lam) u
  exact h.2.1

theorem double_left (u : R.weyl) :
    Preserves (E := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.doubleSpan P c lam u) := by
  have h := both_preserve (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action
    (rightAction P c lam) (Z.irreducible P c lam) u
  exact h.1

theorem double_self (u : R.weyl) : Z.irreducible P c lam u ∈ Z.doubleSpan P c lam u := by
  have h := both_preserve (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action
    (rightAction P c lam) (Z.irreducible P c lam) u
  exact h.2.2

/-- The integral action on the actual functions on the Cartan. -/
abbrev integralPolys (R : B.Roots) (lam : B.Weight) :
    Representation ℂ (R.integralGroup lam) (B.h → ℂ) :=
  R.onCartan.comp (R.integralGroup lam).subtype

def occursIn (u : R.weyl) (S : Submodule ℂ (B.h → ℂ)) : Prop :=
  Detects (E := Coh (P.system c.χ lam)) (rightAction P c lam) (integralPolys R lam) (Z.doubleSpan P c lam u) S

theorem occurs_iff (u : R.weyl) (S : Submodule ℂ (B.h → ℂ))
    (hs : Preserves (integralPolys R lam) S) :
    Z.occursIn P c lam u S ↔
    ∃ f : ((rightAction P c lam).subrepresentation _ (Z.double_stable P c lam u)).IntertwiningMap
      ((integralPolys R lam).subrepresentation S hs).dual, f ≠ 0 := by
  have := R.root_geometry.finite
  exact Detects.iff_hom (E := Coh (P.system c.χ lam)) (Z.double_stable P c lam u) hs

/-- The d-th symmetric power has nonzero Hom from the span to its dual. -/
def detected (u : R.weyl) (d : ℕ) : Prop :=
  Z.occursIn P c lam u (Powers.space ⊤ d)

omit N in
/-- Restricting a pairing to a basal span is detected by one basis element. -/
theorem witness (u : R.weyl) {S : Submodule ℂ (B.h → ℂ)} (h : Z.occursIn P c lam u S) :
    ∃ f : (rightAction P c lam).IntertwiningMap (integralPolys R lam).dual,
      ∃ v, Z.below P c lam u v ∧ ∃ p ∈ S, f (Z.irreducible P c lam v) p ≠ 0 := by
  obtain ⟨f,z,hz,p,hp,he⟩ := h
  by_contra hn
  apply he
  clear he
  unfold doubleSpan basal at hz
  induction hz using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    by_contra h
    exact hn ⟨f,v,hv,p,hp,h⟩
  | zero => rw [map_zero]; rfl
  | add _ _ _ _ hx hy => rw [map_add,LinearMap.add_apply,hx,hy,zero_add]
  | smul a _ _ hx => rw [map_smul,LinearMap.smul_apply,hx,smul_zero]

end Standards
end BMSZ.Counting.Continuation.AV
