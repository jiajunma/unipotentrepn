import CombUnipotent.CountingProof.PairedVolume
import CombUnipotent.Orbit.FlagReflection

/-! # Isomorphisms of the oriented standard spaces of Counting §6.1

For a nonzero real orthogonal space use a real anisotropic reflection to
correct the orientation when necessary. In quaternionic type normalization
and the pairing of successive vectors already force preservation.
-/

noncomputable section

namespace BMSZ.Counting.Standard
open BMSZ.Orbit BMSZ.Analysis Module

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {s : Kind} {m n : ℕ}
  {A : FormSpace s V} {D : FormSpace s W}

namespace Volume

theorem dimension (b : Volume A m) : finrank ℂ V = m := by
  simpa using Module.finrank_eq_card_basis b.basis

/-- Equality of top wedges after applying the isometry. -/
def Matches (b : Volume A m) (c : Volume D n) (e : V ≃ₗ[ℂ] W) : Prop :=
  ∃ h : n = m, c.basis.det (e ∘ b.basis ∘ Fin.cast h) = 1

theorem matches_iff (b : Volume A m) (c : Volume D m) (e : V ≃ₗ[ℂ] W) :
    b.Matches c e ↔ ∀ F : W [⋀^Fin m]→ₗ[ℂ] ℂ, F (e ∘ b.basis) = F c.basis := by
  rw [Orientation.wedge_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

theorem sign (b : Volume A m) (c : Volume D m) {e : V ≃ₗ[ℂ] W}
    (he : ClassicalSpace.Preserves A.space D.space e) :
    c.basis.det (e ∘ b.basis) = 1 ∨ c.basis.det (e ∘ b.basis) = -1 := by
  have hg : Orientation.gram D.space (e ∘ b.basis) = Orientation.gram A.space b.basis := by
    ext i j
    exact he.form _ _
  exact Orientation.unit_sign c.basis c.unit (by rw [hg, b.unit])

theorem quaternionic (hs : s = .Dstar) (b : Volume A m) (c : Volume D m)
    {e : V ≃ₗ[ℂ] W} (he : ClassicalSpace.Preserves A.space D.space e) :
    c.basis.det (e ∘ b.basis) = 1 := by
  subst s
  have h : PairedList D.J (b.basis.map e) := (b.paired rfl).map (e := e) he.real
  exact PairedList.det_one D.square (c.paired rfl) h (b.sign c he)

theorem adjust (ho : orthogonal s) (b : Volume A m) (c : Volume D n)
    {e : V ≃ₗ[ℂ] W} (he : ClassicalSpace.Preserves A.space D.space e) :
    ∃ f : V ≃ₗ[ℂ] W, ClassicalSpace.Preserves A.space D.space f ∧ b.Matches c f := by
  have hmn := b.dimension.symm.trans (e.finrank_eq.trans c.dimension)
  subst n
  rcases b.sign c he with h | h
  · exact ⟨e, he, rfl, h⟩
  by_cases hs : s = .Dstar
  · exact ⟨e, he, rfl, b.quaternionic hs c he⟩
  by_cases hm : m = 0
  · subst m
    have hv : e ∘ b.basis = ⇑c.basis := funext fun i ↦ Fin.elim0 i
    refine ⟨e, he, rfl, ?_⟩
    change c.basis.det (e ∘ b.basis) = 1
    rw [hv, c.basis.det_self]
  have hd : D.space.d = 1 := by
    change dot s = 1
    cases s <;> simp [orthogonal, dot, oddFree] at ho hs ⊢
  have hε : D.space.ε = 1 := by
    change symmetry s = 1
    simp [symmetry, ho]
  obtain ⟨g, hg, hdet, _⟩ := (Isotropic.bot D.space).opposite_det hε hd
    (by rw [c.dimension]; simp [Nat.pos_of_ne_zero hm])
  have hi : ClassicalSpace.Preserves D.space D.space g := ⟨rfl, rfl, hg.1, hg.2⟩
  refine ⟨e.trans g, he.trans hi, rfl, ?_⟩
  change c.basis.det (g.toLinearMap ∘ (e ∘ b.basis)) = 1
  rw [c.basis.det_comp, hdet, h, neg_one_mul, neg_neg]

end Volume

namespace ClassicalData

variable (X : ClassicalData s V) (Y : ClassicalData s W)

/-- Preservation of the original form, J and the prescribed orientation.
The chosen Cartan operators need not intertwine. -/
def Preserves (e : V ≃ₗ[ℂ] W) : Prop :=
  (∀ x y, Y.B (e x) (e y) = X.B x y) ∧ (∀ x, Y.J (e x) = e (X.J x)) ∧
    ∀ h : orthogonal s, (X.orientation h).2.Matches (Y.orientation h).2 e

theorem classify : (∃ e, X.Preserves Y e) ↔ X.form.indices ⊤ = Y.form.indices ⊤ := by
  rw [← X.toFormSpace.classify Y.toFormSpace]
  constructor
  · rintro ⟨e, hb, hj, _⟩
    exact ⟨e, hb, hj⟩
  · rintro ⟨e, hb, hj⟩
    by_cases ho : orthogonal s
    · have he : ClassicalSpace.Preserves X.space Y.space e := ⟨rfl, rfl, hb, hj⟩
      obtain ⟨f, hf, hm⟩ := Volume.adjust ho (X.orientation ho).2 (Y.orientation ho).2 he
      exact ⟨f, hf.form, hf.real, fun _ ↦ hm⟩
    · exact ⟨e, hb, hj, fun h ↦ (ho h).elim⟩

end ClassicalData

end BMSZ.Counting.Standard
