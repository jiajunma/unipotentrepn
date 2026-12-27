import CombUnipotent.Analysis.IntegralInfinitesimalStable
import CombUnipotent.Analysis.IntegralInfinitesimalCompact

/-! # Actual tangent-vector lifts on the polarized rectangular matrix space -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

open ClassicalSpace.MomentTangent
variable {V W ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {xs : DualPart}
  {b : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)}
  {a : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)} {x v : ι → ℂ}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι] in
theorem lift_variation (hd : C.IsHoweDual D)
    (hs : range b = C.polarization D) (hi : ker b = ⊥)
    {p : Module.End ℂ V} {q : Module.End ℂ W} (hp : p ∈ C.k) (hq : q ∈ D.k) :
    ∃ F : Module.End ℂ (ι → ℂ), ∀ z, b (F z) = variation (b z) p q := by
  obtain ⟨l,hl⟩ := b.exists_leftInverse_of_injective hi
  let m : Module.End ℂ (V →ₗ[ℂ] W) :=
    { toFun := fun f ↦ variation f p q
      map_add' := by
        intro f g
        ext y
        simp only [variation,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply,map_add]
        abel
      map_smul' := by
        intro c f
        ext y
        simp only [variation,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,
          RingHom.id_apply,smul_sub] }
  refine ⟨l.comp (m.comp b),?_⟩
  intro z
  have hv : m (b z) ∈ range b := by
    rw [hs]
    exact variation_mem hd (show b z ∈ C.polarization D by rw [← hs]; exact mem_range_self _ _) hp hq
  obtain ⟨y,hy⟩ := hv
  change b (l (m (b z))) = m (b z)
  rw [← hy,← LinearMap.comp_apply l b,hl,LinearMap.id_apply]

theorem global_field (hd : C.IsHoweDual D)
    (hs : range b = C.polarization D) (hi : ker b = ⊥)
    (ha : ∀ z, a z = C.bilAdjoint D (b z))
    {p : Module.End ℂ V} {q : Module.End ℂ W} (hp : p ∈ C.k) (hq : q ∈ D.k)
    (he : b v = variation (b x) p q) :
    ∃ F : Module.End ℂ (ι → ℂ), F x = v ∧
      Jacobian.Stable ((rankIdeal Set.univ xs).map (pullback a b)) (linearField F) := by
  obtain ⟨F,hF⟩ := lift_variation hd hs hi hp hq
  refine ⟨F,(ker_eq_bot.mp hi) ((hF x).trans he.symm),?_⟩
  apply stable_map _ (field_stable q) (pullback_commutes a b F q ?_)
  intro z
  rw [ha,ha,hF]
  exact orbit_derivative hp.1 hq.1

theorem point_motion (hd : C.IsHoweDual D)
    (hs : range b = C.polarization D)
    (ha : ∀ z, a z = C.bilAdjoint D (b z))
    (h : DualPart.RegularDescent xs (finrank ℂ W))
    (hx : HasColumns (C.momentLeft D (b x)) xs)
    (hy : Below (C.momentRight D (b x)) (DualPart.momentDescent xs (finrank ℂ W)))
    {L : Module.Dual ℂ (MvPolynomial ι ℂ)}
    (hL : L ∈ Jacobian.ann ((rankIdeal Set.univ (DualPart.momentDescent xs (finrank ℂ W))).map
      (pullback a b)) x) :
    ∃ p ∈ C.k, ∃ q ∈ D.k, b (Jacobian.coords x L) = variation (b x) p q := by
  let v := Jacobian.coords x L
  let F := fun p : Poly W ↦ L (Jacobian.offset x (pullback a b p))
  have hf (z : ι → ℂ) : b z ∈ C.polarization D := by rw [← hs]; exact mem_range_self _ _
  have hy' := source_columns hx hy h
  have hj : Jet (point (C.momentRight D (b x))) (point (derivative C D (b x) (b v))) F := by
    have hh := (jet_ann hL).pullback a b
    rw [ha,ha] at hh
    exact hh
  have hz (p) (hp : p ∈ rankIdeal Set.univ (DualPart.momentDescent xs (finrank ℂ W))) :
      F p = 0 := by
    have hm : pullback a b p ∈ Jacobian.maxAt x := by
      apply RingHom.mem_ker.mpr
      rw [← aeval_eq_eval,pullback_eval,ha]
      exact hp _ (Set.mem_univ _) hy
    change L (Jacobian.offset x _) = 0
    rw [Jacobian.offset_zero hm]
    exact Jacobian.ann_iff.mp hL _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp))
  have ht := source_tangent hj hy' (C.momentRight_mem_p D hd _ (hf x))
    (derivative_mem hd (hf x) (hf v)) Set.univ hz
  exact (orbit_exact hd (hf x) (hf v) hx hy h).mp ht

theorem lift_at_point (hd : C.IsHoweDual D)
    (hs : range b = C.polarization D) (hi : ker b = ⊥)
    (ha : ∀ z, a z = C.bilAdjoint D (b z))
    (h : DualPart.RegularDescent xs (finrank ℂ W))
    (hx : HasColumns (C.momentLeft D (b x)) xs)
    (hy : Below (C.momentRight D (b x)) (DualPart.momentDescent xs (finrank ℂ W))) :
    Jacobian.Lifts ((rankIdeal Set.univ (DualPart.momentDescent xs (finrank ℂ W))).map
      (pullback a b)) x := by
  intro L hL
  obtain ⟨p,hp,q,hq,he⟩ := point_motion hd hs ha h hx hy hL
  obtain ⟨E,hE,hh⟩ := global_field (xs := DualPart.momentDescent xs (finrank ℂ W))
    hd hs hi ha hp hq he
  refine ⟨_,hh,fun i ↦ ?_⟩
  exact ((linearField_jet E x).coord i).trans (congrFun hE i)

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal
