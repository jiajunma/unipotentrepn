import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryBilinear

/-! # Exact content of closure under the scalar-source full lift -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace OrdinaryPair
open GoodCoinvariant
open InducedUnitary (operators)
open Analysis.SectionTen.Moment
variable {S R : ClassicalGroup} (W : OscillatorChoice.Standard R S)

variable {G H : Type} [Group G] [Group H] {A B : Theory.Action (G × H)} {Y : Theory.Action G}

theorem coinvariant_map (e : A.V ≃L[ℂ] B.V)
    (he : ∀ g h x, e (A.act (g,h) x) = B.act (g,h) (e x))
    (hy : B.Coinvariants Y) : (GoodCoinvariant.quotient A).Quotient Y := by
  obtain ⟨q,hq,ho,hk,eq⟩ := hy
  let t := q.comp e.toContinuousLinearMap
  let N := Analysis.relations (GoodCoinvariant.right A)
  have hN : N ≤ t.toLinearMap.ker := by
    rw [show N = A.relations from GoodCoinvariant.relations A]
    refine Submodule.topologicalClosure_minimal _ ?_ t.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨h,x,rfl⟩
    have hx : e (A.act (1,h) x - x) ∈ q.toLinearMap.ker := by
      rw [map_sub,he,hk]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h,e x,rfl⟩)
    exact hx
  let u := N.liftQL t hN
  have su : Function.Surjective u := by
    intro y
    obtain ⟨x,rfl⟩ := hq y
    exact ⟨N.mkQ (e.symm x),congrArg q (e.apply_symm_apply x)⟩
  have ou : IsOpenMap u := by
    intro s hs
    have ht : IsOpen (N.mkQ ⁻¹' s) := hs.preimage N.continuous_mkQ
    have hu := (ho.comp e.toHomeomorph.isOpenMap) _ ht
    change IsOpen ((u ∘ N.mkQ) '' (N.mkQ ⁻¹' s)) at hu
    rw [Set.image_comp,Set.image_preimage_eq _ N.mkQ_surjective] at hu
    exact hu
  refine ⟨u,?_,su,ou⟩
  intro g x
  obtain ⟨v,rfl⟩ := N.mkQ_surjective x
  change q (e (A.act (g,1) v)) = Y.act g (q (e v))
  rw [he,eq]

local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

theorem closure_iff : (restricted W).Closed ↔ Filtered W.cover (full W) := by
  refine ⟨filtered W,?_⟩
  intro hf X hx B e Y hy
  change X = scalar S at hx
  subst X
  obtain ⟨i,hi⟩ := e
  let t : (oscillator W).V ≃L[ℂ] B.V := (unit (Model W.l)).symm.trans i
  have ht (g : R.G) (h : S.G) (x : (oscillator W).V) :
      t ((oscillator W).act (g,h) x) = B.act (g,h) (t x) := by
    have u (v : Model W.l) : t v = i (pureTensor (1 : ℂ) v) :=
      congrArg i (CompletedTensor.fixedLeft_apply (1 : ℂ) v)
    exact (u _).trans ((hi g h (1 : ℂ) x).trans (congrArg (B.act (g,h)) (u x).symm))
  have q := coinvariant_map (A := oscillator W) (B := B) t ht hy
  exact ⟨q,quotient_filtered W hf Y q⟩

end OrdinaryPair
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
