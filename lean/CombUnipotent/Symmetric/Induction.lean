import CombUnipotent.Symmetric.Counting
import CombUnipotent.Unitary.ReadFlag

/-! # Barbasch wavefront support and the unitary induction map in (7.16) -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction Wreath.Source Continuation
open BMSZ.TypeA BMSZ.Orbit
variable {n m : ℕ} {P Q : YoungDiagram}
variable {xs : DualPart} {p : ℕ} {cv : Bool} {pq : Signs}
variable {U : Type}
open BMSZ.TypeA.Induction
variable {g b : DualPart} {hs : xs.SortedGE} {V X : Type}

/-- A weak form of the wavefront calculation. We need a top orbit
and a parabolic realization of each such orbit. A single induced
representation can have several of them, as in Remark 7.8. -/
structure WavefrontInduction (s : Split xs (required cv xs) g b) (pq : Signs)
    (cl : SignFixed (diagram g s.sortedG) (residual pq b.sum) → X)
    (wf : V → X) (topWF : U → Set SYD) (ind : V → U) : Prop where
  meets (v : V) : (topWF (ind v)).Nonempty
  flag (v : V) (o : SignFixed (diagram g s.sortedG) (residual pq b.sum))
    (h : wf v = cl o) (F : SYD) (hf : F ∈ topWF (ind v)) : Occurs b o.val.val F

variable {s : Split xs (required cv xs) g b} {ρ : space hs (required cv xs)}
  {σ : space s.sortedG (required cv g)}
  {D : atPoint hs _ ρ} {A : atPoint s.sortedG _ σ}
  {e : D.Translation U} {d : A.Translation V}
  {cl : SignFixed (diagram g s.sortedG) (residual pq b.sum) → X}
  {wf : V → X} {topWF : U → Set SYD} {ind : V → U}

theorem eq_7_15 (e : D.Translation U) (d : A.Translation V)
    (h : UnitaryInput hs cv pq ρ) (hg : UnitaryInput s.sortedG cv (residual pq b.sum) σ)
    (hp : ∀ x ∈ xs, 0 < x) (ha : b.sum ≤ pq.1) (hb : b.sum ≤ pq.2) :
    Nat.card U = Nat.card V := by
  rw [unitary_count e h hp,unitary_count d hg (s.positive hp).1]
  exact TypeA.eq_7_15 hs s ha hb

theorem eq_7_16_injective [Fintype V] (F : Wavefront A d cl wf)
    (hd : d.basal = A.slice.basal) (bar : WavefrontInduction s pq cl wf topWF ind) :
    Function.Injective ind := by
  let f := F.eq_7_12 hd s.required_good
  intro u v he
  obtain ⟨E,hu⟩ := bar.meets u
  have hv : E ∈ topWF (ind v) := he ▸ hu
  have tu := bar.flag u (f u) (F.closure hd s.required_good u) _ hu
  have tv := bar.flag v (f v) (F.closure hd s.required_good v) _ hv
  apply f.injective
  exact Subtype.ext (Subtype.ext ((erase_all (tu.mem s.sortedB)).symm.trans
    (erase_all (tv.mem s.sortedB))))

theorem thm_7_7 [Fintype V] [Finite U]
    (e : D.Translation U) (h : UnitaryInput hs cv pq ρ)
    (hg : UnitaryInput s.sortedG cv (residual pq b.sum) σ)
    (hp : ∀ x ∈ xs, 0 < x) (ha : b.sum ≤ pq.1) (hb : b.sum ≤ pq.2)
    (F : Wavefront A d cl wf) (hd : d.basal = A.slice.basal)
    (bar : WavefrontInduction s pq cl wf topWF ind) :
    Nat.card U = Nat.card V ∧ Function.Bijective ind := by
  have hc := eq_7_15 (s := s) e d h hg hp ha hb
  exact ⟨hc,TypeA.complete (eq_7_16_injective F hd bar) hc.symm⟩

/-- The top-dimensional signed diagrams of the induced packet.
The conclusion uses actual parabolic incidence at the top dimension. -/
theorem top_orbit [Fintype V] (hp : ∀ x ∈ xs, 0 < x) (ha : b.sum ≤ pq.1) (hb : b.sum ≤ pq.2)
    (F : Wavefront A d cl wf) (hd : d.basal = A.slice.basal)
    (bar : WavefrontInduction s pq cl wf topWF ind) {v : V} {L : SYD}
    (hl : L ∈ topWF (ind v)) :
    L.cols = xs ∧ L.sig = pq ∧
      recover L b = (F.eq_7_12 hd s.required_good v).val.val := by
  let o := F.eq_7_12 hd s.required_good v
  have h := (bar.flag v o (F.closure hd s.required_good v) L hl).mem s.sortedB
  have hc : o.val.val.cols = g := o.val.prop.trans
    (YoungDiagram.colLens_ofColLens (s.positive hp).1)
  refine ⟨?_,?_,erase_all h⟩
  · rw [support_columns h,hc,s.merge]
  · rw [support_signature h,TypeA.add_iff ha hb]
    exact o.prop

theorem thm_2_16 [Fintype V] [Finite U] (e : D.Translation U)
    (h : UnitaryInput hs cv pq ρ) (hg : UnitaryInput s.sortedG cv (residual pq b.sum) σ)
    (hp : ∀ x ∈ xs, 0 < x) (ha : b.sum ≤ pq.1) (hb : b.sum ≤ pq.2)
    (F : Wavefront A d cl wf) (hd : d.basal = A.slice.basal)
    (bar : WavefrontInduction s pq cl wf topWF ind) :
    Function.Bijective ind := (thm_7_7 e h hg hp ha hb F hd bar).2

theorem odd_cover {τ : space hs (required true xs)} {C : atPoint hs _ τ}
    (ev : C.Translation U) (h : UnitaryInput hs true pq τ)
    (hp : ∀ x ∈ xs, 0 < x) (ho : xs.sum % 2 = 1) :
    Nat.card U = 0 :=
  (unitary_count ev h hp).trans (thm_2_15_cover_odd hs ho pq)

end BMSZ.Counting.Symmetric
