import CombUnipotent.MYD.TypedTwist

/-! # Closure of the four ordinary theta lifts and the associated-cycle recursion

Both signs of B give the same source and target row conditions.
The span statement allows arbitrary integer coefficients and cancellations.
-/

namespace BMSZ.Orbit.MYD
open _root_.ILS _root_.ACResult
variable {γ δ : RootType} {E : ILS} {L : ACResult}

theorem realize_typed (h : ∀ r ∈ L, ILS.ValidFor r.2 γ) :
    L.realize ∈ markedSpan (ordinary γ) := by
  induction L with
  | nil => exact Submodule.zero_mem _
  | cons r L ih =>
    obtain ⟨n,X⟩ := r
    rw [show (n,X) :: L = [(n,X)] ++ L from rfl,realize_append]
    refine Submodule.add_mem _ ?_ (ih (fun r hr ↦ h r (List.mem_cons_of_mem _ hr)))
    have hm := generator_mem ((typed_iff_validFor γ X).mpr (h (n,X) List.mem_cons_self))
    simpa [generator,realize,Finsupp.smul_single] using (markedSpan _).smul_mem n hm

private theorem singleton_valid (hE : Typed (ordinary γ).dual E) :
    ∀ r ∈ ([(1,E)] : ACResult), ILS.ValidFor r.2 γ.dualDescent := by
  rw [← ordinary_dual,typed_iff_validFor] at hE
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact hE

theorem linearTheta_generator (γ : RootType) (p q : ℤ) (E : ILS) :
    linearTheta γ p q (generator E) = realize ((E.thetaLift γ p q).map (Prod.mk 1)) := by
  rw [generator,linearTheta,linear_single (op := fun X ↦ X.thetaLift γ p q)
    (fun X ↦ X.thetaLift_pad γ p q),one_smul]
  rfl

/-- Executable theta lift on arbitrary integral combinations of marked diagrams. -/
theorem theta_maps (γ : RootType) (p q : ℤ) :
    (markedSpan (ordinary γ).dual).map (linearTheta γ p q) ≤ markedSpan (ordinary γ) := by
  apply maps_span
  intro X hX
  have he : generator X = realize [(1,X)] := by simp [generator,realize]
  rw [he,← realize_theta]
  exact realize_typed (thetaLift_valid _ γ p q (singleton_valid hX))

/-- In particular neither choice of pre- or post-twist affects closure. -/
theorem step_maps (γ : RootType) (p q : ℤ) (e w : Fin 2) :
    (markedSpan (ordinary γ).dual).map (AC.linearStep γ p q e w) ≤ markedSpan (ordinary γ) := by
  apply maps_span
  intro X hX
  have he : generator X = realize [(1,X)] := by simp [generator,realize]
  rw [he,← AC.realize_step]
  exact realize_typed (AC.step_valid _ γ p q e w (singleton_valid hX))

theorem step_maps_of_lift (hd : γ.IsLiftFrom δ) (p q : ℤ) (e w : Fin 2) :
    (markedSpan (ordinary δ)).map (AC.linearStep γ p q e w) ≤ markedSpan (ordinary γ) := by
  have hh : ordinary δ = (ordinary γ).dual := by
    rcases hd with rfl|rfl
    · exact ordinary_dual _
    · rw [ordinary_dual,dual_dual]
  rw [hh]
  exact step_maps _ _ _ _ _

theorem chain_maps {ds : List ACStepData} (h : AC.Compatible γ ds) :
    (markedSpan (ordinary γ)).map (AC.linearChain ds) ≤
      markedSpan (ordinary (AC.finalType γ ds)) := by
  induction ds generalizing γ with
  | nil =>
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  | cons d ds ih =>
    rintro _ ⟨x,hx,rfl⟩
    have he := step_maps_of_lift h.1.1 d.p d.q d.ε_τ d.ε_wp (Submodule.mem_map_of_mem hx)
    exact ih h.2 (Submodule.mem_map_of_mem he)

noncomputable def thetaMap (γ : RootType) (p q : ℤ) :
    markedSpan (ordinary γ).dual →ₗ[ℤ] markedSpan (ordinary γ) :=
  (linearTheta γ p q).restrict fun _ hv ↦ theta_maps γ p q (Submodule.mem_map_of_mem hv)

noncomputable def stepMap (γ : RootType) (p q : ℤ) (e w : Fin 2) :
    markedSpan (ordinary γ).dual →ₗ[ℤ] markedSpan (ordinary γ) :=
  (AC.linearStep γ p q e w).restrict fun _ hv ↦ step_maps γ p q e w (Submodule.mem_map_of_mem hv)

end BMSZ.Orbit.MYD
