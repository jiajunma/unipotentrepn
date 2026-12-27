import CombUnipotent.Analysis.IntegralFockCompact

/-! # The equivariant surjection on associated gradeds in Lemma 8.4 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module TensorProduct
open scoped Classical TensorProduct

variable {V W X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {F : Layers V X} {T : Layers W Y}
  {ι : Type*} [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  [SMulCommClass (Poly V) (Poly W) (Pol ι)]
  {q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y}
  {K L H D : Type*} [Group K] [Group H] [Fintype D]
  [TopologicalSpace X] {P : Paths V H D} {i : K →* H} {r : H → X →L[ℂ] X}
  {a : K → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) L a}

/-- Compact compatibility is imposed on the ordinary polynomial tensors.
Both outside characters are included in the actions on the Fock factor. -/
structure Compact (hF : Layers.Good P i r F)
    (b : TargetMove (Poly V) (Poly W) L a) (q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y) where
  t : L → Module.End ℂ Y
  homogeneous : ∀ k, Degree (a k)
  zero : ∀ k, a k 0 = 0
  add : ∀ k p w, a k (p+w) = a k p + a k w
  diagonal : ∀ k p m (x : F.space m), q (a k p) (r (i k) x.val) = q p x.val
  graded : ∀ l, Degree (b.move l)
  equiv : ∀ l p x, t l (q p x) = q (b.move l p) x

variable {hF : Layers.Good P i r F}

namespace Compact
variable (C : Compact hF b q) (B : Raising F q W)
  (h : MomentAction V ι) (hs : Source F q)

omit [SMulCommClass (Poly V) (Poly W) (Pol ι)] in
include C in
theorem invariant (k : K) (p : Pol ι) (z : F.Gr) :
    B.pair (a k p) (hF.compact k z) = B.pair p z := by
  rw [compact_eq]
  exact B.invariant (a k) (C.homogeneous k) (C.zero k) (C.add k) _
    (fun n ↦ hF.stable n k) (C.diagonal k) p z

def action (l : L) : B.layers.Gr →+ B.layers.Gr :=
  B.target_move (b.move l) (C.graded l) (C.t l) (C.equiv l)

def projection (C : Compact hF b q) (B : Raising F q W) (h : MomentAction V ι) (hs : Source F q) : Theta (Poly V) (Poly W) a hF.compact →ₗ[Poly W] B.layers.Gr :=
  (B.balanced h hs).descend (C.invariant B)

theorem onto : Function.Surjective (C.projection B h hs) := B.onto h hs (C.invariant B)

theorem equivariant (l : L) (z : Theta (Poly V) (Poly W) a hF.compact) :
    C.projection B h hs (b.action hF.compact l z) = C.action B l (C.projection B h hs z) :=
  (B.balanced h hs).equivariant (C.invariant B)
    (fun l ↦ B.equivariant (b.move l) (C.graded l) (C.t l) (C.equiv l)) l z

theorem formula {d m : ℕ} (p : Slot ι d) (x : F.space m) :
    C.projection B h hs ((Moment.diagonal (Poly V) (Poly W) a hF.compact).mkQ
      (p.val ⊗ₜ[Poly V] F.term m x)) =
      B.layers.term (d/2+m) (B.pure p x) := B.pair_term p x

omit [SMulCommClass (Poly V) (Poly W) (Pol ι)] in
include C in
theorem stable (n : ℕ) (l : L) (y : Y) (hy : y ∈ B.layers.space n) : C.t l y ∈ B.layers.space n :=
  Fock.stable F q _ (C.graded l) _ (C.equiv l) n y hy

include C h hs in
theorem finite [Module.Finite (Poly W) (Theta (Poly V) (Poly W) a hF.compact)] :
    Module.Finite (Poly W) B.layers.Gr := B.finite_gr h hs (C.invariant B)

end Compact
end BMSZ.Analysis.SectionTen.Moment.Fock
