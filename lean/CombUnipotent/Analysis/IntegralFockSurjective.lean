import CombUnipotent.Analysis.IntegralFockSymbol

/-! # Surjectivity from the image filtration in Lemma 8.4 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module TensorProduct
open scoped Classical TensorProduct

variable {V W X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {F : Layers V X} {T : Layers W Y}
  {ι : Type*} [Algebra (Poly W) (Pol ι)] {q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y}

namespace Raising
variable (B : Raising F q W)

theorem term_mem (S : Submodule (Poly W) B.layers.Gr)
    (h : ∀ p z, B.pair p z ∈ S) (n : ℕ) (y : Y) (hy : y ∈ level F q n) :
    B.layers.term n ⟨y,hy⟩ ∈ S := by
  let R := S.restrictScalars ℂ
  change B.layers.term n _ ∈ R
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨d,m,p,x,hm,rfl⟩ := hy
    rcases hm.eq_or_lt with h'|h'
    · subst n
      have hp := h p.val (F.term m x)
      rw [B.pair_term] at hp
      exact hp
    cases n with
    | zero => omega
    | succ n =>
      rw [B.layers.term_zero n _]
      · exact R.zero_mem
      exact slot_mem F q p x (show d/2 + m ≤ n by omega)
  | zero =>
    change B.layers.term n 0 ∈ R
    rw [map_zero]
    exact R.zero_mem
  | add x y hx hy h₁ h₂ =>
    change B.layers.term n ((⟨x,hx⟩ : B.layers.space n) + ⟨y,hy⟩) ∈ R
    rw [map_add]
    exact R.add_mem h₁ h₂
  | smul c x hx h₁ =>
    change B.layers.term n (c • (⟨x,hx⟩ : B.layers.space n)) ∈ R
    rw [map_smul]
    exact R.smul_mem c h₁

theorem span (S : Submodule (Poly W) B.layers.Gr) (h : ∀ p z, B.pair p z ∈ S) :
    S = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨z,rfl⟩ := B.layers.lower.mkQ_surjective y
  obtain ⟨n,hn⟩ := z.property.2
  rw [B.layers.expand z n hn]
  exact S.sum_mem fun m _ ↦ B.term_mem S h m _ _

variable [Algebra (Poly V) (Pol ι)] [SMulCommClass (Poly V) (Poly W) (Pol ι)]
  {K : Type*} {a : K → Pol ι → Pol ι} {u : K → F.Gr →+ F.Gr}
  (h : MomentAction V ι) (hs : Source F q)

theorem onto (hk : ∀ k p z, B.pair (a k p) (u k z) = B.pair p z) :
    Function.Surjective ((B.balanced h hs).descend hk) := by
  apply LinearMap.range_eq_top.mp
  apply B.span
  exact fun p z ↦ ⟨_,(B.balanced h hs).descend_tmul hk p z⟩

include h hs in
theorem finite_gr (hk : ∀ k p z, B.pair (a k p) (u k z) = B.pair p z)
    [Module.Finite (Poly W) (Theta (Poly V) (Poly W) a u)] :
    Module.Finite (Poly W) B.layers.Gr :=
  Module.Finite.of_surjective _ (B.onto h hs hk)

end Raising
end BMSZ.Analysis.SectionTen.Moment.Fock
