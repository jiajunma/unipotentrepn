import CombUnipotent.CountingProof.StandardGroups

/-! # The faithful ordinary action induced by Counting (6.23)

Conjugate the two block actions by the isomorphism of standard spaces.
The determinant test retains the prescribed orientation in the orthogonal
cases. For the covered labels this is the action on the base group.
-/

noncomputable section

namespace BMSZ.Counting.Standard
open BMSZ.Orbit BMSZ.Analysis BMSZ.TypeA.Induction Module

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {s : Kind} {q : Bool} {e : (U × W) ≃ₗ[ℂ] V}
  {P : Subgroup (U ≃ₗ[ℂ] U)} {Q : Subgroup (W ≃ₗ[ℂ] W)}
  {R : Subgroup (V ≃ₗ[ℂ] V)}

def blockHom (e : (U × W) ≃ₗ[ℂ] V)
    (h : ∀ g ∈ P, ∀ k ∈ Q, blockMap e (g, k) ∈ R) : P × Q →* R where
  toFun p := ⟨blockMap e (p.1.val, p.2.val), h _ p.1.property _ p.2.property⟩
  map_one' := Subtype.ext ((blockMap e).map_one)
  map_mul' x y := Subtype.ext ((blockMap e).map_mul (x.1.val, x.2.val) (y.1.val, y.2.val))

theorem blockHom_injective (h : ∀ g ∈ P, ∀ k ∈ Q, blockMap e (g, k) ∈ R) :
    Function.Injective (blockHom e h) := by
  intro x y he
  have hm : (x.1.val, x.2.val) = (y.1.val, y.2.val) :=
    block_injective e (congrArg Subtype.val he)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hm)) (Subtype.ext (congrArg Prod.snd hm))

theorem blockHom_apply (h : ∀ g ∈ P, ∀ k ∈ Q, blockMap e (g, k) ∈ R)
    (g : P) (k : Q) (x : U) (y : W) :
    (blockHom e h (g, k)).val (e (x, y)) = e (g.val x, k.val y) :=
  block_apply e g.val k.val x y

theorem block_commute {J : U →ₗ⋆[ℂ] U} {K : W →ₗ⋆[ℂ] W} {L : V →ₗ⋆[ℂ] V}
    (h : ∀ x y, L (e (x, y)) = e (J x, K y))
    {g : U ≃ₗ[ℂ] U} {k : W ≃ₗ[ℂ] W}
    (hg : ∀ x, J (g x) = g (J x)) (hk : ∀ y, K (k y) = k (K y)) :
    ∀ z, L (blockMap e (g, k) z) = blockMap e (g, k) (L z) := by
  intro z
  obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective z
  rw [block_apply, h, h, block_apply, hg, hk]

theorem LinearData.blocks {B : LinearData q U} {G : LinearData q W} {X : LinearData q V}
    (h : Intertwines (B.product G).J X.J e.toLinearMap) :
    ∀ g ∈ B.group, ∀ k ∈ G.group, blockMap e (g, k) ∈ X.group :=
  fun _ hg _ hk ↦ block_commute (J := B.J) (K := G.J) (L := X.J)
    (e := e) (fun x y ↦ h (x, y)) hg hk

theorem UnitaryData.blocks {B : UnitaryData U} {G : UnitaryData W} {X : UnitaryData V}
    (h : Isometry.Preserves (B.product G).form X.form e) :
    ∀ g ∈ B.group, ∀ k ∈ G.group, blockMap e (g, k) ∈ X.group := by
  intro g hg k hk v w
  obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective v
  obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective w
  rw [block_apply, block_apply, h, h]
  exact congrArg₂ (· + ·) (hg x a) (hk y b)

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]

theorem ClassicalData.blocks {B : ClassicalData s U} {G : ClassicalData s W}
    {X : ClassicalData s V} {he : Even (finrank ℂ U)}
    (h : (B.product G he).Preserves X e) :
    ∀ g ∈ B.group, ∀ k ∈ G.group, blockMap e (g, k) ∈ X.group := by
  intro g hg k hk
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v w
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective v
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective w
    change X.B (blockMap e (g, k) (e (x, y))) (blockMap e (g, k) (e (a, b))) = _
    rw [block_apply, block_apply, h.1]
    exact (congrArg₂ (· + ·) (hg.1.1 x a) (hk.1.1 y b)).trans (h.1 (x, y) (a, b)).symm
  · exact block_commute (J := B.J) (K := G.J) (L := X.J) (e := e)
      (fun x y ↦ h.2.1 (x, y)) hg.1.2 hk.1.2
  · intro ho
    rw [block_det, hg.2 ho, hk.2 ho, one_mul]

end BMSZ.Counting.Standard
