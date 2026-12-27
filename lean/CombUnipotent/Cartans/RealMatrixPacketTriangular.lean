import CombUnipotent.Cartans.RealMatrixPacketInduction

/-! # Continuation on a basis filtered by Cartan orbits -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (T : OrbitTable G) (σ : Representation ℂ T.ambient V)
  (b : Basis T.Space ℂ V) (r : T.C → ℕ)

theorem generators_induction {W : Type} [Group W] [Finite W] {S : Set W}
    (hS : Subgroup.closure S = ⊤) (p : W → Prop)
    (hs : ∀ w ∈ S, p w) (h1 : p 1) (hm : ∀ g h, p g → p h → p (g*h)) (w : W) : p w := by
  have hw : w ∈ Submonoid.closure S := by
    rw [← Subgroup.closure_toSubmonoid_of_finite, hS]
    trivial
  exact Submonoid.closure_induction (motive := fun g _ ↦ p g) hs h1
    (fun g h _ _ ↦ hm g h) hw

abbrev shift (w : T.ambient) (x : T.Space) := PointsOf.move T.fullRow w x

theorem shift_one (x : T.Space) : T.shift 1 x = x :=
  have he {W : Type} [Group W] (L : Line W) (y : L.Points) : L.move 1 y = y :=
    one_smul _ _
  congrArg (Sigma.mk x.1) (he (T.row x.1).line x.2)

theorem shift_mul (g h : T.ambient) (x : T.Space) :
    T.shift (g*h) x = T.shift g (T.shift h x) :=
  have he {W : Type} [Group W] (L : Line W) (u v : W) (y : L.Points) :
      L.move (u*v) y = L.move u (L.move v y) :=
    mul_smul _ _ _
  congrArg (Sigma.mk x.1) (he (T.row x.1).line g h x.2)

theorem shift_base (i : T.C) (k : T.stab i) :
    T.shift k.val (T.start i) = T.start i := by
  apply congrArg (Sigma.mk i)
  exact ((T.row i).line.fixed_origin _).mpr ⟨k,rfl⟩

theorem shift_out (x : T.Space) : T.shift x.2.out (T.start x.1) = x := by
  apply congrArg (Sigma.mk x.1)
  exact ((T.row x.1).line.move_origin _).trans (Quotient.out_eq x.2)

def entry (w : T.ambient) (x y : T.Space) : ℂ := b.repr (σ w (b x)) y

/-- A generator may add arbitrary terms of strictly lower level. The coefficient
on its own orbit is left unspecified, even at fixed points. -/
def TriangularAt (w : T.ambient) : Prop :=
  ∀ x y : T.Space, r x.1 ≤ r y.1 → y ≠ T.shift w x → T.entry σ b w x y = 0

theorem triangular_one : T.TriangularAt σ b r 1 := by
  intro x y _ h
  rw [shift_one] at h
  simp [entry, h]

theorem entry_mul {g h : T.ambient} (hg : T.TriangularAt σ b r g)
    (hh : T.TriangularAt σ b r h) {x z : T.Space} (hxz : r x.1 ≤ r z.1) :
    T.entry σ b (g*h) x z = T.entry σ b g (T.shift h x) z * T.entry σ b h x (T.shift h x) := by
  let _ := Fintype.ofFinite T.Space
  unfold entry
  rw [map_mul, ← LinearMap.toMatrix_apply]
  change LinearMap.toMatrix b b (σ g ∘ₗ σ h) z x = _
  rw [LinearMap.toMatrix_comp b b b, Matrix.mul_apply]
  simp only [LinearMap.toMatrix_apply]
  apply Finset.sum_eq_single (T.shift h x)
  · intro y _ hy
    by_cases he : r x.1 ≤ r y.1
    · exact mul_eq_zero_of_right _ (hh x y he hy)
    · have hn : z ≠ T.shift g y := by
        intro hz
        subst z
        exact he hxz
      exact mul_eq_zero_of_left (hg y z ((le_of_not_ge he).trans hxz) hn) _
  · simp

theorem triangular_mul {g h : T.ambient} (hg : T.TriangularAt σ b r g)
    (hh : T.TriangularAt σ b r h) : T.TriangularAt σ b r (g*h) := by
  intro x z hxz hn
  rw [shift_mul] at hn
  rw [T.entry_mul σ b r hg hh hxz, hg (T.shift h x) z hxz hn, zero_mul]

end BMSZ.Counting.Cartans.OrbitTable
