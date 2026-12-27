import CombUnipotent.Analysis.IntegralFockImage

/-! # Descending polynomial tensors to a smooth quotient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module MeasureTheory QuotientDual
open scoped Classical TensorProduct

variable {K L H G J ι D I : Type*} [Group L] [Group H] [Group G]
  [Fintype D] [Fintype I]
  {X Y V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {F : Layers V X} {B : Joint F ι J K}
  {q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y}

structure Relations (B : Joint F ι J K) (q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y) : Prop where
  lie : ∀ j p (x : alg F), q (B.oscillator j p) x.val + q p (B.source j x).val = 0
  compact : ∀ k p (x : alg F), q (B.compact k p) (B.move k x).val = q p x.val

namespace Relations

def proj (R : Relations B q) : B.Lift →ₗ[ℂ] Y :=
  B.relations.liftQ (TensorProduct.lift (q.compl₂ (alg F).subtype)) (by
    apply Submodule.span_le.mpr
    rintro _ (⟨j,p,x,rfl⟩|⟨k,p,x,rfl⟩)
    · rw [SetLike.mem_coe,LinearMap.mem_ker,map_add]
      exact R.lie j p x
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact R.compact k p x)

theorem proj_value (R : Relations B q) (p : Pol ι) (x : alg F) :
    R.proj (B.value p x.val) = q p x.val := by
  rw [B.value_alg]
  rfl

theorem induction {C : B.Lift → Prop}
    (h : ∀ p (x : alg F), C (B.value p x.val))
    (ha : ∀ x y, C x → C y → C (x+y)) (z : B.Lift) : C z := by
  obtain ⟨w,rfl⟩ := B.relations.mkQ_surjective z
  induction w using TensorProduct.inductionOn with
  | tmul p x => rw [← B.value_alg]; exact h _ _
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy

theorem intertwines (R : Relations B q) (A : Module.End ℂ (Pol ι)) (h : B.Central A)
    (T : Module.End ℂ Y) (ht : ∀ p (x : alg F), q (A p) x.val = T (q p x.val)) (z : B.Lift) :
    R.proj (h.induced z) = T (R.proj z) := by
  induction z using induction with
  | h p x => rw [Joint.Central.apply,proj_value,proj_value]; exact ht _ _
  | ha x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

variable [Group K] [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  [Fintype ι]
  {a : K → Pol ι → Pol ι} {N : Type*} {b : TargetMove (Poly V) (Poly W) N a}
  {P : Paths V H D} {i : K →* H} {r : H → X →L[ℂ] X} {hF : Layers.Good P i r F}
  (R : Relations B q) (D₁ : Representation hF B b)
  (α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))
  (hα : algebraMap (Poly V) (Pol ι) = pullback α β)
  (hβ : algebraMap (Poly W) (Pol ι) = pullback β α)
  {j : L →* G} {t : G →* (Y →L[ℂ] Y)} {P' : Paths W G I} (A : Differential P' t)
  (τ : L → N)
  [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L]
  [MeasurableSpace L] [BorelSpace L] {dk : Measure L} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure] [dk.IsInvInvariant]
  [PolynormableSpace ℂ Y] [T2Space Y] [FirstCountableTopology Y] [BaireSpace Y]

theorem filtered
    (hc : ∀ y, Continuous fun l ↦ t (j l) y)
    (ha : Admissible dk j t)
    (hg : Module.Finite (Poly W) (D₁.layers α β hβ).Gr)
    (hd : DenseRange R.proj)
    (hk : ∀ l p (x : alg F), q (b.move (τ l) p) x.val = t (j l) (q p x.val))
    (he : ∀ u p (x : alg F), q ((D₁.tgtTail u).op (creation u) p) x.val =
      A.act u (q p x.val)) :
    ∃ (T : Layers W Y) (hT : Layers.Good P' j t T)
      (p : (D₁.layers α β hβ).Gr →ₗ[Poly W] T.Gr),
      Function.Surjective p ∧ ∀ l x, p (D₁.action α β hα hβ (τ l) x) = hT.compact l (p x) := by
  let C := D₁.compactData (of_pullback α β hα)
  let M := D₁.raising (of_pullback β α hβ)
  refine filtered_image (F := M.layers) hc ha A (finite _ _ hF.finite)
    (exhaustive _ _ B.spans) hg (fun l ↦ C.t (τ l)) (fun n l ↦ C.stable M n (τ l))
    R.proj hd ?_ ?_
  · intro l z
    exact R.intertwines _ (D₁.central (of_pullback α β hα) (τ l)) (t (j l)).toLinearMap (hk l) z
  exact fun u ↦ R.intertwines _ (D₁.tgtCentral u) (A.act u) (he u)

end Relations

end BMSZ.Analysis.SectionTen.Moment.Fock
