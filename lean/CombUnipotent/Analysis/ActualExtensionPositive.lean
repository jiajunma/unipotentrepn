import CombUnipotent.Analysis.ActualExtensionPlane

/-!
# The actual oscillator signatures in Theorem 6.15

The smaller oscillator for an odd orthogonal target is naturally defined
over the linear symplectic group. Its scalar model can be used after
pullback to the metaplectic cover without changing exponents or rank.
-/

noncomputable section
namespace BMSZ.Analysis.ActualExtension
open RootDensity MeasureTheory

def linearSource (a : Signature) : Signature where
  kind := Positive.source a.kind
  p := a.p
  q := a.q
  valid := by
    have h := a.valid
    cases he : a.kind <;> rw [he] at h <;> exact h

theorem linearSource_invariants (a : Signature) :
    (linearSource a).dim = a.dim ∧ (linearSource a).rank = a.rank ∧
    (linearSource a).kind.mult = a.kind.mult ∧
    (linearSource a).kind.nu a.dim = a.kind.nu a.dim := by
  refine ⟨rfl,?_⟩
  obtain ⟨k,p,q,h⟩ := a
  cases k <;> exact ⟨rfl,rfl,rfl⟩

variable {s a x y : Signature}

theorem Pieces.source (h : Pieces s a x y) :
    (linearSource a).kind = y.kind.dual ∧
    (linearSource a).kind.nu (linearSource a).dim ≤ y.dim := by
  rw [(linearSource_invariants a).1,(linearSource_invariants a).2.2.2]
  exact ⟨h.kinds.2.symm,h.weak_size⟩

theorem Pieces.exceptional (h : Pieces s a x y) :
    SplitPlane y a ↔ a.kind = .D ∧ a.p = 1 ∧ a.q = 1 := by
  refine ⟨And.right,fun e ↦ ⟨?_,e⟩⟩
  rw [h.cut]
  simp [size,e.1,Signature.dim,e.2.1,e.2.2]

/-- These are precisely the two scalar models used by
`Positive.SmoothSplit.ofModel`, written with the actual dimensions. -/
theorem Pieces.models (h : Pieces s a x y) {K : Type*} {l : ℕ}
    (A : K → Model l →ₗ[ℝ] Model l) (u v : Model l) (t : Coord a.rank) (z : ℂ) :
    (InModel A u v x.kind.mult a.dim x.dim t (0 : Coord 0) z ↔
      InModel A u v a.kind.mult a.dim (s.dim - Positive.cut a.kind a.dim) t (0 : Coord 0) z) ∧
    (InModel A u v y.kind.mult (linearSource a).dim y.dim t (0 : Coord 0) z ↔
      InModel A u v a.kind.mult a.dim (Positive.cut a.kind a.dim) t (0 : Coord 0) z) := by
  rw [h.multiplicities.1,h.multiplicities.2,h.dimensions.1,h.dimensions.2,
    (linearSource_invariants a).1]
  exact ⟨Iff.rfl,Iff.rfl⟩

variable {G : Type*} [MeasurableSpace G] [Group G] {dg : Measure G}
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {τ : Positive.Action G Q} {W : Prop} {μ : ℝ}

theorem Pieces.weak (h : Pieces s a x y)
    (D : Positive.Data dg a.kind a.rank a.dim s.dim μ)
    (chh : Positive.CHH88 dg τ W)
    (edge : a.kind = .D → a.p = 1 → a.q = 1 → W)
    (S : Submodule ℂ Q) (hd : Dense (S : Set Q))
    (hb : ∀ v : S, D.Last (Positive.coeff τ v v)) : W := by
  refine ActualExtension.weak D.T D.Y h.weak_size chh ?_ S hd ?_
  · intro he
    exact edge he.2.1 he.2.2.1 he.2.2.2
  · rw [h.dimensions.2]
    exact hb

/-- The weak containment input for the positivity proof now has
only one exceptional signature. -/
theorem weak_piece (ha : a.kind = s.kind.dual)
    (D : Positive.Data dg a.kind a.rank a.dim s.dim μ)
    (chh : Positive.CHH88 dg τ W)
    (edge : a.kind = .D → a.p = 1 → a.q = 1 → W)
    (S : Submodule ℂ Q) (hd : Dense (S : Set Q))
    (hb : ∀ v : S, D.Last (Positive.coeff τ v v)) : W := by
  obtain ⟨x,y,h⟩ := pieces ha ((ActualMargins.parity_extra s a ha).mpr D.size)
  exact h.weak D chh edge S hd hb

end BMSZ.Analysis.ActualExtension
