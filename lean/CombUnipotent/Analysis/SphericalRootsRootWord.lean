import CombUnipotent.Analysis.SphericalRootsImmersion

/-! # A long-word chart from its tangent map and finite weight identities -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory Polar Polar.Tangent

variable {R : Signature} {m n : ℕ} {o : Order R n}
  {G H B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {A : Axis G R} {T : Frame R m K B}
  {V : Realization A T} {J : Subgroup G}

namespace Raw
variable {L : Subgroup G} {C : Triangular.Chart L (w o)}
  (ps : List (Letter C J)) (p : Fin (dim ps) ≃ Fin n)

def normalized (x : Coord n) := (weyl ps : G)⁻¹ * eval ps (x ∘ p)

theorem cont : Continuous (normalized ps p) :=
  continuous_const.mul ((continuous ps).comp (continuous_pi fun i ↦ continuous_apply (p i)))

omit [IsTopologicalGroup G] in
theorem origin : normalized ps p 0 = 1 := inv_mul_cancel _

omit [IsTopologicalGroup G] in
theorem scale (hw : ∀ t i, weights ps t i = w o t (p i)) (t : Coord R.rank) (x : Coord n) :
    (axis C t)⁻¹ * normalized ps p x * axis C t = normalized ps p (dilate (w o t) x) := by
  have he := congrArg Inv.inv (weyl_action ps t)
  rw [mul_inv_rev,mul_inv_rev] at he
  have hd : dilate (weights ps t) (x ∘ p) = dilate (w o t) x ∘ p :=
    funext fun i ↦ by simp only [dilate,hw,Function.comp_apply]
  rw [normalized,normalized,← mul_assoc,he,mul_assoc,mul_assoc,action,inv_mul_cancel_left,hd]

omit [IsTopologicalGroup G] in
theorem reverse (hv : shift ps (height R) = -height R) (s : ℝ) :
    axis C (s • height R) * (weyl ps : G) = (weyl ps : G) * axis C (-(s • height R)) := by
  rw [weyl_action,← neg_smul,shift_smul,hv,smul_neg,neg_smul,neg_neg]

omit [IsTopologicalGroup G] in
theorem read (x : Coord (dim ps)) :
    (weyl ps : G) * normalized ps p (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) p x) =
      eval ps x := by
  have he : MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) p x ∘ p = x := by
    funext i
    rw [Function.comp_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  rw [normalized,mul_inv_cancel_left,he]

end Raw

/-- Root coordinates are checked on the tangent product and the signed action of
the simple roots. There is no global multiplication identity in this input. -/
structure RootWord (V : Realization A T) (J : Subgroup G)
    (E : Germ A o) (h : Monotone (w o (height R))) where
  ps : List (Letter (E.chart h) J)
  perm : Fin (Raw.dim ps) ≃ Fin n
  weights : ∀ t i, Raw.weights ps t i = w o t (perm i)
  reverse : Raw.shift ps (height R) = -height R
  D : Coord n →L[ℝ] B
  deriv : HasStrictFDerivAt (V.rep ∘ Raw.normalized ps perm) D 0
  inj : Function.Injective D

namespace RootWord
variable {E : Germ A o} {h : Monotone (w o (height R))} (W : RootWord V J E h)

def immersion : Immersion V o where
  u := Raw.normalized W.ps W.perm
  cont := Raw.cont _ _
  zero := Raw.origin _ _
  scale t x := by
    have he := Raw.scale W.ps W.perm W.weights t x
    rw [E.axis h] at he
    exact he
  D := W.D
  deriv := W.deriv
  inj := W.inj

def path : RootPath V o := W.immersion.rootPath

def u := Raw.weyl W.ps

omit [IsTopologicalGroup H] [FiniteDimensional ℝ B] in
theorem reversal (s : ℝ) :
    A.a (s • height R) * (W.u : G) = (W.u : G) * A.a (-(s • height R)) := by
  rw [← E.axis h,← E.axis h]
  exact Raw.reverse W.ps W.reverse s

theorem rewrite : Rewrite (E.chart h) (W.path.chart h) := E.rewrite W.path.observable.germ h

theorem compact : compactPart (W.path.chart h) J = compactPart (E.chart h) J := by
  ext k
  change k ∈ compactPart (W.path.observable.germ.chart h) J ↔ _
  rw [W.path.observable.germ.compact_iff,E.compact_iff]

variable [T2Space G] [SecondCountableTopology G] [CompactSpace J] (P : Adapted V J)

def word : RawWord (P.opposite W.path h W.u W.reversal).data where
  factors := W.ps.map W.rewrite.letter
  perm := (finCongr (W.rewrite.dim W.ps)).trans W.perm
  relation x := by
    rw [W.rewrite.eval,Raw.permute_eq]
    let y := Raw.resize (W.rewrite.dim W.ps) x
    let z := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) W.perm y
    change Raw.eval W.ps y * (W.u : G)⁻¹ =
      (W.u : G) * (Raw.normalized W.ps W.perm z * A.a 0) * (W.u : G)⁻¹
    rw [A.zero,mul_one]
    exact congrArg (· * (W.u : G)⁻¹) (Raw.read W.ps W.perm y).symm

def presentation (hk : ∀ g : G, V.proj g ∈ K → g ∈ J)
    (hm : Meets (compactPart (E.chart h) J)) : Presentation R A.B J n (m+R.rank) :=
  P.fromFrame W.path h W.u W.reversal hk (W.word P) (W.compact.symm ▸ hm)

end RootWord
end BMSZ.Analysis.Positive.ClassicalRoots
