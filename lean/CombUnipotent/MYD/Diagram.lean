import CombUnipotent.MYD.Quasi

/-! # The marked diagrams of a fixed orbit

Use exactly the positive BV columns as indices. The free abelian
group still identifies lists differing only by zero padding. -/

namespace ILS

theorem IsOrthogonal.tail_symplectic {E : ILS} (h : E.IsOrthogonal) : IsSymplectic E.tail := by
  cases E with
  | nil => intro i hi; simp at hi
  | cons a E =>
    intro i hi he
    exact h (i+1) (Nat.succ_lt_succ hi) (by omega)

theorem IsSymplectic.tail_orthogonal {E : ILS} (h : E.IsSymplectic) : IsOrthogonal E.tail := by
  cases E with
  | nil => intro i hi; simp at hi
  | cons a E =>
    intro i hi he
    exact h (i+1) (Nat.succ_lt_succ hi) (by omega)

theorem ValidFor.tail {E : ILS} {γ δ : RootType} (h : E.ValidFor γ) (hl : γ.IsLiftFrom δ) :
    ValidFor E.tail δ := by
  rcases hl with rfl|rfl
  · cases γ <;> first | exact IsOrthogonal.tail_symplectic h | exact IsSymplectic.tail_orthogonal h
  · cases δ <;> first | exact IsOrthogonal.tail_symplectic h | exact IsSymplectic.tail_orthogonal h

/-- The post-twist of an orthogonal step, before the independent determinant. -/
def outerPost (E : ILS) (e : Fin 2) := if e = 1 then E.twistBD 1 (-1) else E

@[simp] theorem outerPost_twice (E : ILS) (e : Fin 2) : (E.outerPost e).outerPost e = E := by
  unfold outerPost; split
  · exact E.twistBD_involutive _ _ (.inl rfl) (.inr rfl)
  · rfl

@[simp] theorem innerPreTwist_twice (E : ILS) (e : Fin 2) :
    (E.innerPreTwist e).innerPreTwist e = E := by
  unfold innerPreTwist; split
  · exact E.twistBD_involutive _ _ (.inr rfl) (.inr rfl)
  · rfl

end ILS

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD
variable {dp : DualPart} {x : ℕ} {E F : ILS} {γ δ : RootType} {τ : PBP} {w : PPSet}

/-- Membership in the marked diagram set of the dual orbit, with no
restriction on the real form other than the row conditions. -/
structure IsDiagram (dp : DualPart) (γ : RootType) (E : ILS) : Prop where
  valid : E.ValidFor γ
  shape : HasShape E.unmark (bvCols dp γ)
  width : E.length = (bvCols dp γ).length

theorem cycle_diagram (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ)
    {r : ℤ × ILS} (hr : r ∈ τ.cycle w) : IsDiagram dp γ r.2 :=
  ⟨by rw [← ((mem_extended _ _ _ _).mp ht).2.1]; exact (τ.cycle_valid_sign w r hr).1,computeAC_shape h ht (τ.computeAC_eq w) r hr,
    cycle_width h ht r hr⟩

theorem IsDiagram.of_ordinary (h : IsDiagram dp γ E) (he : ordinary γ = ordinary δ) :
    IsDiagram dp δ E := by
  have hv : E.ValidFor δ := by
    have ha := h.valid
    cases γ <;> cases δ <;> first | exact ha | simp [ordinary] at he
  exact ⟨hv,by rw [← bvCols_of_ordinary he]; exact h.shape,by rw [← bvCols_of_ordinary he]; exact h.width⟩

theorem IsDiagram.transport (h : IsDiagram dp γ E) (hv : F.ValidFor γ)
    (hu : F.unmark = E.unmark) : IsDiagram dp γ F := by
  refine ⟨hv,hu.symm ▸ h.shape,?_⟩
  simpa only [ILS.unmark,List.length_map,h.width] using congrArg List.length hu

theorem IsDiagram.T (h : IsDiagram dp γ E) (hm : γ = .C ∨ γ = .M) (j : ℤ) :
    IsDiagram dp γ (E.charTwistCM j) := by
  apply h.transport _ (E.unmark_T j)
  rcases hm with rfl|rfl <;> exact ILS.IsSymplectic.charTwistCM h.valid _

theorem IsDiagram.twist (h : IsDiagram dp γ E) (ho : PBP.IsB γ ∨ γ = .D)
    {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    IsDiagram dp γ (E.twistBD a b) := by
  apply h.transport _ (E.unmark_twist ha hb)
  rcases ho with (rfl|rfl)|rfl <;> exact ILS.IsOrthogonal.twistBD h.valid _ _

theorem IsDiagram.post (h : IsDiagram dp γ E) (ho : PBP.IsB γ ∨ γ = .D) (e : Fin 2) :
    IsDiagram dp γ (E.outerPost e) := by
  unfold ILS.outerPost; split
  · exact h.twist ho (.inl rfl) (.inr rfl)
  · exact h

theorem IsDiagram.det (h : IsDiagram dp γ E) (ho : PBP.IsB γ ∨ γ = .D) (e : Fin 2) :
    IsDiagram dp γ (E.innerPreTwist e) := by
  unfold ILS.innerPreTwist; split
  · exact h.twist ho (.inr rfl) (.inr rfl)
  · exact h

theorem IsDiagram.tail (hd : IsDiagram (x :: dp) γ E) (h : OrbitInput (x :: dp) γ)
    (hq : Quasi (x :: dp) γ) (hl : γ.IsLiftFrom δ) : IsDiagram dp δ E.tail := by
  refine ⟨hd.valid.tail hl,?_,?_⟩
  · intro i
    have he := hd.shape (i+1)
    rw [get_tail,get_tail (bvCols _ _),tail_cols] at he
    rw [hq.cols h hl,show ILS.unmark E.tail = E.unmark.tail by cases E <;> rfl]
    exact he
  · simp only [hq.cols h hl,List.length_tail,hd.width]

theorem IsDiagram.head_size (h : IsDiagram dp γ E) :
    (mark E).1.natAbs + (mark E).2.natAbs = first (bvCols dp γ) - second (bvCols dp γ) := by
  have ha : first (cols E.unmark) = first (bvCols dp γ) := h.shape 0
  have hb : second (cols E.unmark) = second (bvCols dp γ) := h.shape 1
  have hh := rows_split E.unmark
  rw [← abs_mark,absPair] at hh
  rw [← ha,← hb,first_cols,second_cols]
  omega

theorem IsDiagram.nonempty (hd : IsDiagram (x :: dp) γ E) (h : OrbitInput (x :: dp) γ)
    (hn : orbitDim (x :: dp) γ ≠ oddDimension γ) : E ≠ [] := by
  have hw := hd.width
  rw [bv_width_step h (.inl rfl) hn] at hw
  intro he
  simp [he] at hw

theorem IsDiagram.diagonal (hd : IsDiagram dp γ E) (hm : γ = .C ∨ γ = .M) :
    mark E = (↑(standardParameter dp γ),↑(standardParameter dp γ)) := by
  have h : (mark E).1 = (mark E).2 ∧ 0 ≤ (mark E).1 := by
    have hs : E.IsSymplectic := by rcases hm with rfl|rfl <;> exact hd.valid
    cases E with
    | nil => exact ⟨rfl,le_rfl⟩
    | cons a E => exact hs 0 (Nat.succ_pos _) rfl
  have he := hd.head_size
  unfold standardParameter
  ext <;> omega

theorem IsDiagram.nil_of_base (hd : IsDiagram dp γ E) (h : OrbitInput dp γ)
    (hn : orbitDim dp γ = 0) : E = [] := by
  have hu : oddDimension γ = 0 := by
    cases γ <;> simp [orbitDim,oddDimension] at hn ⊢
  apply List.length_eq_zero_iff.mp
  rw [hd.width,base_width h (hn.trans hu.symm),hu]

end DualPart
