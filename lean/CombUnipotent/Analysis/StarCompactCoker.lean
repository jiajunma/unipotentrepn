import CombUnipotent.Analysis.StarCompactInvariant

/-! # The full quotient acting on the cokernel in part (d) -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {U V W Z : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {B : Pairing U V} {C : Pairing W Z} {f : U →L[ℂ] W}
variable {G E F X Y : Type*}
  [MeasurableSpace G] {dg : Measure G}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {A : G → Pairing E F}
  {a : G → U →L[ℂ] U} {b : G → W →L[ℂ] W}
  {p : CompletedTensor E U →L[ℂ] X} {q : CompletedTensor E W →L[ℂ] Y}
variable {D : Type*}
  {s : D → U →L[ℂ] U} {s' : D → W →L[ℂ] W}
  {t : D → X →L[ℂ] X} {t' : D → Y →L[ℂ] Y}
variable {T : Type*} [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
  [IsTopologicalAddGroup E] [IsTopologicalAddGroup W] [IsTopologicalAddGroup T]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ W] [ContinuousConstSMul ℂ T]
  [FirstCountableTopology E] [FirstCountableTopology W]
  [IsTopologicalAddGroup Y]
  {d : X →L[ℂ] Y} {l : W →L[ℂ] T}
  {π : G → E →L[ℂ] E} {ρ : G → T →L[ℂ] T} {τ : D → T →L[ℂ] T}

open CompletedTensor

omit [MeasurableSpace G] in
theorem cokernel_descends (hs : Function.Surjective l) (ho : IsOpenMap l)
    (he : l.ker = f.range) (hC : IsClosed (Set.range d))
    (hq : Function.Surjective q) (oq : IsOpenMap q)
    (hd : ∀ z, d (p z) = q (map (ContinuousLinearMap.id ℂ E) f z))
    (hinv : ∀ h z, q (diagonal π b h z) = q z)
    (hl : ∀ g w, l (b g w) = ρ g (l w)) :
    ∃ L : Full (diagonal π ρ) →L[ℂ] Cokernel d,
      Function.Surjective L ∧ IsOpenMap L ∧ ∀ z,
        L (proj (diagonal π ρ) (map (ContinuousLinearMap.id ℂ E) l z)) = d.range.mkQ (q z) := by
  let M := map (ContinuousLinearMap.id ℂ E) l
  let R := diagonal π ρ
  let r := d.range.mkQL.comp q
  have : IsClosed (d.range : Set Y) := hC
  have : T2Space (Cokernel d) := inferInstanceAs (T2Space (Y ⧸ d.range))
  have hk : M.ker ≤ r.ker := by
    rw [show M.ker = _ from StarClosure.tensor_kernel f l hs ho he]
    apply Submodule.topologicalClosure_minimal _ _ r.isClosed_ker
    rintro _ ⟨x,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨p x,hd x⟩
  obtain ⟨hmo,hms⟩ := CompletedTensor.map_open_surjective (ContinuousLinearMap.id ℂ E)
    l Function.surjective_id hs (fun s h ↦ by simpa) ho
  obtain ⟨a,has,hao,ha⟩ := through_open M.toLinearMap r.toLinearMap M.continuous hms hmo
    r.continuous (d.range.mkQ_surjective.comp hq) (d.range.isOpenMap_mkQ.comp oq) hk
  change ∀ z, a (M z) = r z at ha
  have hv (g : G) : M.comp (diagonal π b g) = (R g).comp M := by
    apply CompletedTensor.ext
    intro x w
    simp [M,R,diagonal,hl]
  have ha' (g : G) (z : CompletedTensor E T) : a (R g z) = a z := by
    obtain ⟨w,rfl⟩ := hms z
    rw [← show M (diagonal π b g w) = R g (M w) from DFunLike.congr_fun (hv g) w,ha,ha]
    exact congrArg d.range.mkQ (hinv g w)
  have hm : (relations R).mkQ.ker ≤ a.ker := by
    rw [Submodule.ker_mkQ]
    exact relations_le_ker R a.toLinearMap a.isClosed_ker ha'
  obtain ⟨L,hLs,hLo,hL⟩ := through_open (relations R).mkQ a.toLinearMap
    (relations R).continuous_mkQ (relations R).mkQ_surjective
    (relations R).isOpenMap_mkQ a.continuous has hao hm
  exact ⟨L,hLs,hLo,fun z ↦ (hL (M z)).trans (ha z)⟩

omit [MeasurableSpace G] [IsTopologicalAddGroup E] [IsTopologicalAddGroup W]
  [IsTopologicalAddGroup T] [PolynormableSpace ℂ E] [PolynormableSpace ℂ W]
  [ContinuousConstSMul ℂ T] [FirstCountableTopology E] [FirstCountableTopology W] in
theorem cokernel_equivariant_of_descent (hs : Function.Surjective l)
    (hd : ∀ k x, d (t k x) = t' k (d x))
    (ht : ∀ k w, l (s' k w) = τ k (l w))
    (hc : ∀ k g z, τ k (ρ g z) = ρ g (τ k z)) (hC : IsClosed (Set.range d))
    (hq : IntegralTests.Tracks q s' t')
    (L : Full (diagonal π ρ) →L[ℂ] Cokernel d)
    (hL : ∀ z, L (proj (diagonal π ρ) (map (ContinuousLinearMap.id ℂ E) l z)) =
      d.range.mkQ (q z)) :
    ∀ k z, L (second π ρ (τ k) (hc k) z) = cokAction hd k (L z) := by
  have : IsClosed (d.range : Set Y) := hC
  have : T2Space (Cokernel d) := inferInstanceAs (T2Space (Y ⧸ d.range))
  have hh (x : E) (w : W) :
      L (proj (diagonal π ρ) (pureTensor x (l w))) = d.range.mkQ (q (pureTensor x w)) := by
    simpa only [CompletedTensor.map_pure,ContinuousLinearMap.id_apply] using hL (pureTensor x w)
  intro k z
  suffices he : L.comp (second π ρ (τ k) (hc k)) = (cokAction hd k).comp L from
    DFunLike.congr_fun he z
  apply full_ext
  intro x y
  obtain ⟨w,rfl⟩ := hs y
  rw [ContinuousLinearMap.comp_apply,second_pure,← ht,hh,ContinuousLinearMap.comp_apply,hh,
    cokAction_mk,← hq,CompletedTensor.map_pure,ContinuousLinearMap.id_apply]
end BMSZ.Analysis.StarExact
