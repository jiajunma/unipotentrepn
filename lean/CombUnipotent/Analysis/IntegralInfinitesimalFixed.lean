import CombUnipotent.Analysis.IntegralInfinitesimalStratum

/-! # The two fixed-point specializations in §§8.4 and 8.7 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

open ClassicalSpace.MomentTangent
variable {V W ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {xs : DualPart}
  {b : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)}
  {a : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)} {x v : ι → ℂ}

variable {T : Module.End ℂ V} {Y : Module.End ℂ W}

theorem both_fixed (hd : C.IsHoweDual D)
    (hs : range b = C.polarization D) (hi : ker b = ⊥)
    (ha : ∀ z, a z = C.bilAdjoint D (b z))
    (h : DualPart.RegularDescent xs (finrank ℂ W))
    (ht : HasColumns T xs)
    (hy : Below Y (DualPart.momentDescent xs (finrank ℂ W))) :
    ((RingHom.ker (ev Y)).map (pullback a b) ⊔ (RingHom.ker (ev T)).map (pullback b a)).IsRadical :=
  fixed_target hd hs hi ha h (preserved_point Y)
    (fun _ hp ↦ RingHom.mem_ker.mpr (hp Y (Set.mem_univ Y) hy)) ht

theorem fixed_source (hd : C.IsHoweDual D)
    (hs : range b = C.polarization D) (hi : ker b = ⊥)
    (ha : ∀ z, a z = C.bilAdjoint D (b z))
    (h : DualPart.RegularDescent xs (finrank ℂ W))
    (ht : HasColumns T xs)
    (hy : Below Y (DualPart.momentDescent xs (finrank ℂ W))) :
    ∃ d : Poly V, ev T d ≠ 0 ∧ OrbitFibre.RadicalOff
      ((RingHom.ker (ev Y)).map (pullback a b)) (pullback b a d) := by
  obtain ⟨d,he,hh⟩ := open_locus ha h ht
  refine ⟨d,he.symm ▸ one_ne_zero,?_⟩
  have hm : Preserved (⊥ : Ideal (Poly V)) := by
    intro t q _ _ p hp
    rw [Ideal.mem_bot.mp hp,map_zero]
    exact Ideal.zero_mem _
  have hr := stratum_reduced (d := pullback b a d) hd hs hi ha h (preserved_point Y) hm
    (fun _ hp ↦ RingHom.mem_ker.mpr (hp Y (Set.mem_univ Y) hy))
    (by
      intro z hm' hz
      have hz' := at_point (pullback_zero (le_trans le_sup_left hm'))
      rw [ha] at hz'
      apply hh z hz
      rwa [ClassicalSpace.momentRight,hz'])
  simpa only [Ideal.map_bot,sup_bot_eq] using hr

theorem lemma_8_11_radical (hd : C.IsHoweDual D)
    (hs : range b = C.polarization D) (hi : ker b = ⊥)
    (ha : ∀ z, a z = C.bilAdjoint D (b z))
    (h : DualPart.RegularDescent xs (finrank ℂ W)) (ht : HasColumns T xs) :
    ((rankIdeal (D.p : Set (Module.End ℂ W)) (DualPart.momentDescent xs (finrank ℂ W))).map
      (pullback a b) ⊔ (RingHom.ker (ev T)).map (pullback b a)).IsRadical := by
  let ys := DualPart.momentDescent xs (finrank ℂ W)
  let P := (rankIdeal (Set.univ : Set (Module.End ℂ W)) ys).map (pullback a b)
  let Q := (rankIdeal (D.p : Set (Module.End ℂ W)) ys).map (pullback a b)
  let J := (RingHom.ker (ev T)).map (pullback b a)
  have hp : (P ⊔ J).IsRadical := fixed_target hd hs hi ha h (preserved_rank ys) le_rfl ht
  have hpq : P ≤ Q :=
    Ideal.map_mono (fun _ hf t _ ↦ hf t (Set.mem_univ t))
  have hqp : Q ≤ P.radical := polar_locus a b (fun z ↦ by
    rw [ha]
    exact C.momentRight_mem_p D hd (b z) (by rw [← hs]; exact mem_range_self _ _))
  have he : Q ⊔ J = P ⊔ J := le_antisymm
    (sup_le ((hqp.trans (Ideal.radical_mono le_sup_left)).trans hp) le_sup_right)
    (sup_le_sup_right hpq _)
  change (Q ⊔ J).IsRadical
  rwa [he]

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal
