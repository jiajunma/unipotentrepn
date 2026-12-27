import CombUnipotent.MYD.CMDescentTotalRecovery
import CombUnipotent.MYD.OrthogonalBase
import CombUnipotent.MYD.MarkedProductSupport
import CombUnipotent.MYD.TypedTwist
import CombUnipotent.Construction.MarkedIndices
import Mathlib.Data.Finsupp.Order

/-!
# Recovering a balanced parameter from its weak cycle

For a balanced first pair and a one-column residual BV diagram, the descent
signature set (11.33) already recovers the full source. This applies to
the metaplectic good partition [d,d] and to the symplectic partition [d,d,1].
-/

noncomputable section
namespace BMSZ.Construction.MixedAC
open DualPart Orbit Orbit.SYD Counting
open scoped Classical
variable {dp : DualPart} {γ : RootType} {z : Signs} {x : ℕ}

/-- Nonnegative coefficients prevent cancellation under the forgetful map. -/
theorem weak_support {v : ILS.MarkedCycle} (h : ∀ x ∈ v.support, v x = 1) :
    (MYD.forget v).support = v.support.image MYD.forgetPoint := by
  have hn : 0 ≤ v := by
    intro x
    by_cases hx : x ∈ v.support
    · simp [h _ hx]
    · simp [Finsupp.notMem_support_iff.mp hx]
  exact Finsupp.support_mapDomain_of_nonneg hn MYD.forgetPoint

/-- The descent-signature set is determined by the signed support alone. -/
theorem weak_descent {v w : ILS.MarkedCycle} (hv : ∀ x ∈ v.support, v x = 1)
    (hw : ∀ x ∈ w.support, w x = 1)
    (he : (MYD.forget v).support = (MYD.forget w).support) :
    MYD.descentSigns v = MYD.descentSigns w := by
  rw [weak_support hv, weak_support hw] at he
  let f (a : Point) := intPair (sig (Classical.choose a.property).tail)
  change v.support.image (f ∘ MYD.forgetPoint) = w.support.image (f ∘ MYD.forgetPoint)
  rw [← Finset.image_image, ← Finset.image_image, he]

/-- A genuine signed cycle over the fixed BV columns and ordered signature. -/
theorem weak_over {v : ILS.MarkedCycle} (h : SimpleSupport dp γ z v) :
    Over (ordinary γ) (bvCols dp γ) z (MYD.forget v) := by
  intro y hy
  rw [weak_support (fun x hx ↦ (h.2.2 x hx).1)] at hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨_,E,hd,hz,rfl⟩ := h.2.2 x hx
  have ht := ((MYD.typed_iff_validFor γ E).mpr hd.valid).signed
  obtain ⟨D,ht',hc,hp⟩ := MarkedCount.normalize ht hd.shape
  refine ⟨D,hp.trans (MYD.forgetPoint_eq E).symm,ht',?_,hc⟩
  rw [(fc_sig_congr hp).2]
  rw [unmark_sig] at hz
  simpa [intPair, Prod.ext_iff] using hz

/-- The first signature and the d-tail test recover the unique one-column
orthogonal input, including its terminal tag. -/
private theorem recover_column {b : Bool} {ρ σ : PBP} {w v : PPSet}
    (h : OrbitInput dp (bdLabel b)) (hw : (bvDiagram h).rowLen 0 = 1)
    (u : BDParam dp b ρ w) (t : BDParam dp b σ v)
    (hs : ρ.signature = σ.signature)
    (hd : ρ.paperTailSymbol = some .d ↔ σ.paperTailSymbol = some .d) :
    ρ = σ ∧ w = v := by
  have he : ρ.epsilon = 0 ↔ σ.epsilon = 0 := by
    rw [PBP.epsilon_zero_iff_paperTailSymbol_d (u.column_base h hw).1,
      PBP.epsilon_zero_iff_paperTailSymbol_d (t.column_base h hw).1]
    exact hd
  have he' : ρ.epsilon = σ.epsilon := by omega
  let a : BDExt dp b × Fin 2 := (⟨(ρ,w),u⟩,0)
  let c : BDExt dp b × Fin 2 := (⟨(σ,v),t⟩,0)
  have hm : signedFirstBD h hw a = signedFirstBD h hw c := by
    apply Subtype.ext
    simp only [signedFirstBD, bdFirstMark_eq h hw, a, c, bdEntry, hs, he']
  exact Prod.mk.inj (congrArg (fun z ↦ z.1.val) ((lemma_11_1_b h hw).1 hm))

/-- When the first pair is balanced and the descended BV diagram has width
one, the support alone distinguishes all extended inputs. -/
theorem balanced_weak_injective (h : OrbitInput (x :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (he : x = first dp) (hw : (bvCols dp γ.dualDescent).length = 1) :
    Function.Injective (fun t : CMExt (x :: dp) γ ↦
      (MYD.forget (cmCycle (x :: dp) γ t)).support) := by
  rintro ⟨⟨τ,w⟩,ht⟩ ⟨⟨υ,v⟩,hu⟩ hh
  change (τ,w) ∈ extended (x :: dp) γ at ht
  change (υ,v) ∈ extended (x :: dp) γ at hu
  have u := τ.isDescent_descended
  have t := υ.isDescent_descended
  have ha : MYD.descentSigns (τ.cycle w).realize = MYD.descentSigns (υ.cycle v).realize :=
    weak_descent (ACResult.realize_one (τ.cycle_multiplicity w))
      (ACResult.realize_one (υ.cycle_multiplicity v)) hh
  obtain ⟨hs,hd⟩ := MYD.cm_support_recover h hm ht hu u t ha
  have hi := h.tail
  rw [cm_bd_eq hm] at hi hw
  obtain ⟨hr,hv⟩ := recover_column hi ((bv_first_row hi).trans hw)
    (cm_bd_param h hm ht u) (cm_bd_param h hm hu t) hs (hd he)
  have hw' := (MYD.balanced_painting h hm ht u he).1
  have hv' := (MYD.balanced_painting h hm hu t he).1
  rw [PPSet.descend_symplectic hm, PPSet.descend_symplectic hm] at hv
  apply Subtype.ext
  exact Prod.ext (cm_injective hm (extended_iff.mp ht).1 (extended_iff.mp hu).1 u (hr.symm ▸ t))
    (PPSet.recover (hw'.trans hv'.symm) hv)

namespace Metaplectic

variable {d : ℕ}

/-- The residual weak cycle on the actual Construction labels. -/
def weak (h : OrbitInput [d,d] .M) (z : Signs) (t : Labels [d,d] .M z) : Cycle :=
  MYD.forget (ordinaryCycle h rfl z t)

theorem over (h : OrbitInput [d,d] .M) (t : Labels [d,d] .M z) :
    Over .M [d,d] z (weak h z t) := by
  have ht := weak_over (simple h rfl t)
  simpa only [weak,root,ordinary,bvCols,bvPairs,ite_true] using ht

theorem support_injective (h : OrbitInput [d,d] .M) (z : Signs) :
    Function.Injective (fun t ↦ (weak h z t).support) := by
  have hs : ∀ γ, ordinary γ = .M → γ = root .M := by intro γ; cases γ <;> simp [ordinary,root]
  have ha : twists [d,d] .M = 1 := rfl
  let e : Labels [d,d] .M z ≃ Standard [d,d] .M z :=
    Equiv.prodCongr (nodeEquiv h rfl z) (Equiv.refl _)
  have hi := balanced_weak_injective h (.inr rfl) rfl (by rfl)
  intro a b he
  change (MYD.forget (standardCycle (e a))).support =
    (MYD.forget (standardCycle (e b))).support at he
  rw [standardCM h rfl hs ha,standardCM h rfl hs ha] at he
  exact e.injective ((cmEquiv h rfl hs ha z).injective (Subtype.ext (hi he)))

theorem weak_injective (h : OrbitInput [d,d] .M) (z : Signs) :
    Function.Injective (weak h z) :=
  fun _ _ he ↦ support_injective h z (congrArg Finsupp.support he)

end Metaplectic
end BMSZ.Construction.MixedAC
