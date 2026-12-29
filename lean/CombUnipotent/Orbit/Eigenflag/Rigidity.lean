import CombUnipotent.Orbit.Eigenflag.VelocityForm

/-! # Vanishing of the vertical tangent at every induced top flag -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

/-- In a symmetric two-dimensional gap the generator cannot
move, since its orthogonal is the original line. The same identity
then excludes a movement of every vector in the plane. -/
theorem gap_rigidity (ht : T ∈ C.g) (hs : C.ε * (-1)^j = 1)
    (h : PairSpace C T j P) (hv : FlagVelocity C T D j P)
    (hP : finrank ℂ P = column T (j+1) + 1)
    (hc : column T j = finrank ℂ P + 1) : P.map D ≤ P := by
  obtain ⟨x,hx,hn,_⟩ := gap_generator ht h hP
  obtain ⟨z,w,_,hz,hw,he⟩ := velocity_lift h hv hx
  have hz' : (T^j) z ∈ P := hz.symm ▸ hx
  have hn' : (T^j) z ∉ level T (j+1) := by rwa [hz]
  obtain ⟨y,hy,hne,_⟩ := null_partner ht hs (h.upper hz') hn' (gap_iso ht h hz' hz')
  have hw' : (T^j) w ∈ level T j := by rw [hw]; exact velocity_upper h hv hx
  have hu : D ((T^j) x) ∈ P := by
    rw [← hw,plane_kernel ht h hc hz' hy hne hw']
    exact velocity_null ht hs hv hx hz hw he
  rintro _ ⟨v,hv',rfl⟩
  obtain ⟨a,b,ha,_,hb,hba⟩ := velocity_lift h hv hv'
  have hb' : (T^j) b ∈ level T j := by rw [hb]; exact velocity_upper h hv hv'
  rw [← hb,plane_kernel ht h hc hz' hy hne hb']
  have eq := velocity_pairing hv hx hba
  rw [BilinForm.mem_orthogonal_iff.mp ha _ hu,zero_add] at eq
  change C.B ((T^j) z) b = 0
  rwa [hz]

/-- At fixed matrix and parameter every tangent vector of the
flag is zero in the Grassmannian. Only the moving middle rank
condition at the insertion position is needed. -/
theorem flag_rigidity (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (hv : FlagVelocity C T D (position xs k) P) : P.map D ≤ P := by
  obtain ⟨h,hd⟩ := (single_pair_iff hp ht (top_columns hp hk h₂ hc)).mp hP
  have hg := gap_pattern hp hk h₂ hc
  split at hg
  · rename_i ho
    have hs := sign_at_gap hp.sorted hk h₂ ho
    rw [← he] at hs
    exact gap_rigidity ht hs h hv (by omega) (by omega)
  · have eq : P = level T (position xs k) :=
      Submodule.eq_of_le_of_finrank_eq h.upper (hd.trans hg.1.symm)
    rintro _ ⟨u,hu,rfl⟩
    rw [eq]
    exact velocity_upper h hv hu

end BMSZ.Orbit.Eigenflag
