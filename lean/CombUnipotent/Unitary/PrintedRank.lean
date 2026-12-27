import CombUnipotent.Unitary.Recursion

/-! # Nonzero summands of the printed recursion force a signed path -/

noncomputable section

namespace BMSZ.Theory.UnitaryLift
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction BMSZ.UnitaryFock
open Module LinearMap

open BMSZ.Orbit.SYD

theorem lower_nontrivial {M : System} {g h : GroupLabel} {y : M.R}
    (hf : M.Full g h y) (hn : Nontrivial (M.rep g (M.lift g h y)).V) :
    Nontrivial (M.rep h y).V := by
  by_contra! he
  obtain ⟨T,⟨U⟩,q,hq,_⟩ := hf
  obtain ⟨x,hx⟩ := exists_ne (0 : (M.rep g (M.lift g h y)).V)
  obtain ⟨w,rfl⟩ := hq x
  exact hx (U.zero (q := q) (fun v p ↦ by rw [Subsingleton.elim p 0,map_zero,map_zero]) w)

theorem path_of_rank {t : PUP} (ht : t.shape.colLens ≠ []) {u d : SYD → ℕ}
    (hu : Upper t u d) {E : SYD} (hd : AtMost d E)
    (he : Path false t.descend E) {F : SYD} (hf : 0 < u F) :
    Path false t F ∧ u F ≤ 1 := by
  obtain ⟨hc,hs,he',hn⟩ := printed_step hu hd hf
  refine ⟨?_,hn⟩
  cases hx : t.shape.colLens with
  | nil => exact (ht hx).elim
  | cons a xs => exact .step hx hs (Moment.incident_iff.mpr ⟨hc.trans hx,he'⟩) he

namespace Data
variable (D : Data) (H : D.Inputs) {t : PUP} {x : D.M.R}

structure Survives (t : PUP) (x : D.M.R) : Prop where
  simple : D.Simple t.group x
  bound : D.Bound t.group t.shape.colLens x
  orbit : ∃ F, Path false t F ∧ Single (D.cycle t.group t.shape.colLens x) F

include H

theorem printed_step_live (ht : t.shape.colLens ≠ []) (p : D.Survives t.descend x)
    (hn : Nontrivial (D.M.rep t.group (D.M.lift t.group t.descend.group x)).V) :
    D.Survives t (D.M.lift t.group t.descend.group x) := by
  have hf := (H.completions t ht x).full
  have hf' := H.theta.finite t ht x p.simple hf
  have hμ := H.theta.character t ht x p.simple hf _ p.bound.1
  rw [theta_parameter t ht] at hμ
  obtain ⟨hb,hu⟩ := H.theta.upper t ht x p.simple hf p.bound.2
  have hc := H.classical.series _ _ hf'
  have hr := H.classical.top t
  obtain ⟨F,hF⟩ := hr.detect hc ⟨hμ,hb⟩ hn
  obtain ⟨E,hE,hd⟩ := p.orbit
  have hpath := path_of_rank ht hu.upper hd.1 hE hF
  obtain ⟨hs,h₁⟩ := hr.irreducible hc ⟨hμ,hb⟩ hn (F := F) (fun L hL ↦ by
    obtain ⟨hl,hm⟩ := path_of_rank ht hu.upper hd.1 hE hL
    exact ⟨hl.unique hpath.1,hm⟩)
  exact ⟨⟨hf',hs⟩,⟨hμ,hb⟩,F,hpath.1,h₁⟩

theorem printed_live (t : PUP) (hn : Nontrivial (D.M.rep t.group (D.M.run false t)).V) :
    D.Survives t (D.M.run false t) := by
  generalize hx : t.shape.colLens = xs
  induction xs generalizing t with
  | nil =>
    rw [D.M.run_base false hx]
    have p := D.base H hx
    exact ⟨p.simple,p.bound,t.signData,(empty_iff t).mp hx ▸ Path.base hx,p.top⟩
  | cons a xs ih =>
    have ht : t.shape.colLens ≠ [] := by simp [hx]
    have h' : t.descend.shape.colLens = xs :=
      (shift_cols t.shape).trans (congrArg List.tail hx)
    rw [D.M.run_step false ht] at hn ⊢
    have hl := lower_nontrivial (H.completions t ht (D.M.run false t.descend)).full hn
    exact D.printed_step_live H ht (ih _ hl h') hn

end Data

end BMSZ.Theory.UnitaryLift
