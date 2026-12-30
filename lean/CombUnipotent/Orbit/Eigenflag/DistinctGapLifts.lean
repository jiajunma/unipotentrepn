import CombUnipotent.Orbit.Eigenflag.TopFlags

/-! # Ordered pairs of lifts for different central planes -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {k j : ℕ} {Q : Submodule ℂ V}
  {H F : Module.End ℂ V} {x y : V}

/-- A second plane is available exactly in the exceptional
cases whenever a first one has been specified. -/
theorem second_plane_iff (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P) :
    (∃ Q, admissible C T xs k Q ∧ Q ≠ P) ↔ exceptional o k xs = true := by
  obtain ⟨U,W,hne,h⟩ := top_flags hp hk h₂ he ht hc
  rw [← hne]
  have h' := (h P).mp hP
  constructor
  · rintro ⟨Q,hQ,n⟩
    have := (h Q).mp hQ
    grind
  · intro n
    rcases h' with rfl|rfl
    · exact ⟨W,(h W).mpr (.inr rfl),n.symm⟩
    · exact ⟨U,(h U).mpr (.inl rfl),n⟩

/-- A pair of distinct admissible planes admits lifts in
the specified order with a nonzero pairing. -/
theorem distinct_gap_lifts (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    (hP : admissible C T xs k P) (hQ : admissible C T xs k Q) (n : Q ≠ P) :
    let j := position xs k
    PairSpace C T j P ∧ PairSpace C T j Q ∧
    ∃ x y, (T^j) x ∈ P ∧ (T^j) y ∈ Q ∧ gap_form C T j x y ≠ 0 := by
  have ho := (second_plane_iff hp hk h₂ he ht hc hP).mp ⟨Q,hQ,n⟩
  have hg := gap_pattern hp hk h₂ hc
  simp only [ho,↓reduceIte] at hg
  have hs := sign_at_gap hp.sorted hk h₂ ho
  rw [← he] at hs
  obtain ⟨U,W,x,y,_,hx,hy,hxy,h⟩ := gap_planes ht hs (by omega)
  have hu := (exceptional_flag hp hk h₂ ht hc ho).mp hP
  have hw := (exceptional_flag hp hk h₂ ht hc ho).mp hQ
  refine ⟨hu.1,hw.1,?_⟩
  rcases (h P).mp hu with rfl|rfl <;> rcases (h Q).mp hw with hq|hq
  · exact (n hq).elim
  · exact ⟨x,y,hx,hq.symm ▸ hy,hxy⟩
  · exact ⟨y,x,hy,hq.symm ▸ hx,by rw [gap_symm ht hs]; exact hxy⟩
  · exact (n hq).elim

end BMSZ.Orbit.Eigenflag
