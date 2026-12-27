import CombUnipotent.Theory.FineSectionsProduct

/-! # Descent of a compact vector to a global smooth scalar section -/

noncomputable section

namespace BMSZ.Theory.FineSections
open Analysis.OpenCell.Compact
open FineExterior (RightFinite)
open scoped Classical

variable {G K : Type} [Group G] [Group K] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    {Q : Subgroup G} {i : K →* G} {c : Q →* ℂ}

open Iwasawa

/-- Character restriction to the actual compact stabilizer. -/
def onCompact (i : K →* G) (c : Q →* ℂ) (u : Q.comap i) : ℂ :=
  c ⟨i u.val,u.prop⟩

/-- Smoothness tested after pullback by the product map of the
parabolic decomposition. -/
def PullbackSmooth (Q : Subgroup G) (i : K →* G) (F : G → ℂ) : Prop :=
  ∀ n, Extension.order {d | Direction d} (F ∘ factor Q i) n

omit [TopologicalSpace K] [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup K] [CompactSpace K] in
private theorem consistent {f : K → ℂ}
    (hf : ∀ h : Q.comap i, ∀ k, f (h.val*k) = onCompact i c h * f k)
    {u v : Q × K} (he : factor Q i u = factor Q i v) :
    c u.1 * f u.2 = c v.1 * f v.2 := by
  have h : i (v.2*u.2⁻¹) = ((v.1⁻¹ * u.1 : Q) : G) := by
    change (u.1 : G)*i u.2 = (v.1 : G)*i v.2 at he
    rw [map_mul,map_inv]
    change _ = (v.1 : G)⁻¹ * u.1
    rw [← mul_inv_cancel_right (u.1 : G) (i u.2),he,mul_assoc,inv_mul_cancel_left]
  have hs : v.2*u.2⁻¹ ∈ Q.comap i := by
    change i _ ∈ Q
    rw [h]
    exact Subtype.prop _
  have hx := hf ⟨_,hs⟩ u.2
  change f (v.2*u.2⁻¹*u.2) = c ⟨i (v.2*u.2⁻¹),hs⟩ * f u.2 at hx
  rw [inv_mul_cancel_right,
    show (⟨i (v.2*u.2⁻¹),hs⟩ : Q) = v.1⁻¹*u.1 from Subtype.ext h] at hx
  rw [hx,← mul_assoc,← map_mul,mul_inv_cancel_left]

/-- The section is constructed explicitly by $F(qk)=c(q)f(k)$.
No continuous or smooth global choice of factors is used. -/
theorem descend (hQ : IsClosed (Q : Set G)) (hi : Continuous i)
    (h : ∀ x : G, ∃ q : Q, ∃ k, x = q * i k)
    (hc : Continuous c) {f : C(K,ℂ)} (hf : RightFinite f)
    (hcov : ∀ u : Q.comap i, ∀ k, f (u.val*k) = onCompact i c u * f k) :
    ∃ F : C(G,ℂ), (∀ q : Q, ∀ g : G, F (q*g) = c q * F g) ∧
      PullbackSmooth Q i F ∧ ∀ k, F (i k) = f k := by
  have ho := factor_onto h
  obtain ⟨s,hs⟩ := ho.hasRightInverse
  let F (g : G) := c (s g).1 * f (s g).2
  have he (q : Q) (k : K) : F (q*i k) = c q * f k :=
    consistent (u := s (q*i k)) (v := (q,k)) hcov (hs _)
  have hprod : F ∘ factor Q i = fun u : Q × K ↦ c u.1 * f u.2 :=
    funext fun u ↦ he u.1 u.2
  have hF : Continuous F := by
    rw [((factor_closed hQ hi).isQuotientMap (factor_continuous Q hi) ho).continuous_iff,hprod]
    exact (hc.comp continuous_fst).mul (f.continuous.comp continuous_snd)
  refine ⟨⟨F,hF⟩,?_,?_,?_⟩
  · intro q g
    obtain ⟨b,k,rfl⟩ := h g
    change F ((q : G)*(b*i k)) = c q * F (b*i k)
    rw [← mul_assoc,← Subgroup.coe_mul,he,he,map_mul,mul_assoc]
  · intro n
    change Extension.order _ (F ∘ factor Q i) n
    rw [hprod]
    exact product_order hc hf n ⟨f,orbit_mem f⟩
  · intro k
    simpa using he 1 k

end BMSZ.Theory.FineSections
