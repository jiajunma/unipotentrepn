import CombUnipotent.Analysis.IntegralFockDoubleWord

/-! # Extending compact lifts to homomorphisms on the whole classical group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.CoverData
open Heisenberg Heisenberg.Canonical.Action RootDensity Symplectic Symplectic.Two
  Positive.ClassicalRoots

variable {A U : ClassicalGroup} (a : A.CoverData) (u : U.CoverData)
  (f : A.G →* U.H) (hf : Continuous f)
  (ψ : A.native.K →* U.G) (hψ : Continuous ψ)
  (hp : ∀ k : A.native.K, U.native.cover.proj (ψ k) = f k.val)

include a u hf hψ hp in
theorem lift :
    ∃ Φ : A.G →* U.G, Continuous Φ ∧ (∀ g, U.native.cover.proj (Φ g) = f g) ∧
      ∀ k : A.native.K, Φ k.val = ψ k := by
  have : LocallyCompactSpace A.G := A.native.localG
  have hq : Topology.IsQuotientMap (word (pivot A)) := A.native.word_quotient
  let w := Function.surjInv hq.surjective
  have hw (g) : word (pivot A) (w g) = g := Function.surjInv_eq hq.surjective _
  let t (g) := evaluate f ψ (w g)
  have he (p : A.native.K × A.G) : t (word (pivot A) p) = evaluate f ψ p :=
    a.evaluate_same u f hf ψ hp (hw _)
  have hc : Continuous t := hq.continuous_iff.mpr
    ((u.evaluate_cont f hf ψ hψ).congr fun p ↦ (he p).symm)
  have ht (g) : U.native.cover.proj (t g) = f g :=
    (evaluate_proj f ψ hp (w g)).trans (congrArg f (hw _))
  have hk (k : A.native.K) : t k.val = ψ k :=
    (congrArg t (word_one (pivot A) k).symm).trans ((he (k,1)).trans (u.evaluate_one f ψ k))
  have hm (g h : A.G) : t (g*h) = t g * t h := by
    refine a.agree u (hc.comp (continuous_id.mul continuous_const))
      (hc.mul continuous_const) (fun x ↦ ?_) (fun k ↦ ?_) g
    · change U.native.cover.proj (t (x*h)) = U.native.cover.proj (t x * t h)
      rw [ht,map_mul,map_mul,ht,ht]
    refine a.agree u (hc.comp (continuous_const.mul continuous_id))
      (continuous_const.mul hc) (fun x ↦ ?_) (fun b ↦ ?_) h
    · change U.native.cover.proj (t (k.val*x)) = U.native.cover.proj (t k.val * t x)
      rw [ht,map_mul,map_mul,ht,ht]
    exact (hk (k*b)).trans ((map_mul ψ k b).trans (congrArg₂ (· * ·) (hk k).symm (hk b).symm))
  exact ⟨⟨⟨t,(hk 1).trans (map_one ψ)⟩,hm⟩,hc,ht,hk⟩

include a u in
theorem unique {F T : A.G →* U.G} (hF : Continuous F) (hT : Continuous T)
    (he : ∀ x, U.native.cover.proj (F x) = U.native.cover.proj (T x))
    (hk : ∀ k : A.native.K, F k.val = T k.val) : F = T :=
  MonoidHom.ext (a.agree u hF hT he hk)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.CoverData
