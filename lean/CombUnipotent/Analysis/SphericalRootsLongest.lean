import CombUnipotent.Analysis.SphericalRootsInversions

/-! # Construction of a reduced word with every required real root coordinate -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Inventory Finset

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G]
  {B K : Subgroup G} {C : Triangular.Chart B (w o)}

theorem Simple.positive (P : Simple R) : 0 < P.α (height R) := by
  rw [← dual_half,P.dual_pos,P.half_coroot]
  have hm := P.m_pos
  unfold Shell.dim
  positivity

theorem increasing (x : Coord n)
    (h : ∀ i j : Fin n, i.val + 1 = j.val → x i ≤ x j) : Monotone x := by
  cases n with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ _ => exact Fin.monotone_iff_le_succ.mpr fun i ↦ h _ _ rfl

theorem Simple.terminal (x : Coord R.rank) (h : ∀ P : Simple R, P.α x ≤ 0)
    (a : R.Positive) : R.rootVal x a ≤ 0 := by
  have hi : Monotone x :=
    increasing x fun i j e ↦ sub_nonpos.mp (h (.edge i j e))
  have hu (i : Fin R.rank) (he : 0 < R.short ∨ 0 < R.long) : x i ≤ 0 := by
    have hi' := i.isLt
    let j : Fin R.rank := ⟨R.rank-1,by omega⟩
    have hj : j.val+1 = R.rank := by dsimp [j]; omega
    refine (hi (show i ≤ j by omega)).trans ?_
    by_cases hs : 0 < R.short
    · exact h (.short j hj hs)
    have hh : 2 * x j ≤ 0 := h (.double j hj (by omega) (by omega))
    linarith
  rcases a with ⟨i,(⟨j,(_|_),k⟩|k|k)⟩
  · exact sub_nonpos.mpr (hi (mem_Ioi.mp j.property).le)
  · by_cases he : 0 < R.short ∨ 0 < R.long
    · exact add_nonpos (hu i he) (hu j he)
    have hij : i < j.val := mem_Ioi.mp j.property
    let u : Fin R.rank := ⟨R.rank-2,by omega⟩
    let v : Fin R.rank := ⟨R.rank-1,by omega⟩
    have huv : u.val+1 = v.val := by dsimp [u,v]; omega
    have hv : v.val+1 = R.rank := by dsimp [v]; omega
    have hh : x u + x v ≤ 0 := h (.fork u v huv hv (by omega) (by omega))
    exact (add_le_add (hi (show i ≤ u by omega)) (hi (show j.val ≤ v by omega))).trans hh
  · exact hu i (.inl (Fin.pos k))
  · exact mul_nonpos_of_nonneg_of_nonpos zero_le_two (hu i (.inr (Fin.pos k)))

theorem match_fibres {I J D : Type*} [Fintype I] [Fintype J]
    (f : I → D) (g : J → D) (h : ∀ F : D → ℤ, ∑ i, F (f i) = ∑ j, F (g j)) :
    ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  classical
  have hc (d : D) : Fintype.card {i // f i = d} = Fintype.card {j // g j = d} := by
    specialize h (fun c ↦ if c = d then 1 else 0)
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa only [← Finset.sum_filter,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_one,Int.natCast_inj] using h
  let e (d : D) := Fintype.equivOfCardEq (hc d)
  exact ⟨Equiv.ofFiberEquiv e,fun i ↦ (Equiv.ofFiberEquiv_map e i).symm⟩

namespace Raw

def Done (ps : List (Letter C K)) := ∀ P : Simple R, P.α (shift ps (height R)) ≤ 0

theorem inventory (ps : List (Letter C K)) (h : Ascending ps) (hd : Done ps)
    (F : Forms R.rank → ℤ) : count ps F = tally R F id := by
  let φ (v : Forms R.rank) := Inventory.flip R F v + Inventory.flip R F (-v)
  have he := even ps φ (fun v ↦ by simp [φ,add_comm])
  rw [moved ps F h]
  refine Eq.trans ?_ (he.trans ?_)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hh := lt_of_le_of_ne (Simple.terminal _ hd i) (nonzero ps i)
    simp [φ,Inventory.flip,hh,not_lt.mpr hh.le]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [φ,Inventory.flip,positive_root R i,not_lt.mpr (positive_root R i).le]

theorem permutation (ps : List (Letter C K)) (h : Ascending ps) (hd : Done ps) :
    ∃ p : Fin (dim ps) ≃ Fin n, ∀ t i, weights ps t i = w o t (p i) := by
  obtain ⟨e,he⟩ := match_fibres (fun i t ↦ weights ps t i)
    (fun j t ↦ R.rootVal t j) (inventory ps h hd)
  refine ⟨e.trans o.symm,fun t i ↦ ?_⟩
  rw [w,Equiv.trans_apply,o.apply_symm_apply]
  exact congrFun (he i) t

theorem longest (Z : Letter C K → Prop)
    (h : ∀ P : Simple R, ∃ p : Letter C K, p.factor.root = P ∧ Z p) :
    ∃ ps : List (Letter C K), (∀ p ∈ ps, Z p) ∧ Ascending ps ∧ Done ps := by
  suffices ht : ∀ a : ℕ, ∀ ps : List (Letter C K), (∀ p ∈ ps, Z p) → Ascending ps →
      Fintype.card R.Positive < dim ps + a →
      ∃ qs : List (Letter C K), (∀ q ∈ qs, Z q) ∧ Ascending qs ∧ Done qs by
    exact ht (Fintype.card R.Positive + 1) [] (by simp) True.intro (by simp [dim])
  intro a
  induction a with
  | zero =>
    intro ps _ ha hh
    have := bounded ps ha
    omega
  | succ a ih =>
    intro ps hz ha hb
    by_cases hd : Done ps
    · exact ⟨ps,hz,ha,hd⟩
    unfold Done at hd
    push Not at hd
    obtain ⟨P,hP⟩ := hd
    obtain ⟨p,rfl,hp⟩ := h P
    refine ih (p::ps) (by simp [hp]; exact hz) ⟨hP,ha⟩ ?_
    rw [dim]
    have := p.factor.root.m_pos
    omega

end Raw
end BMSZ.Analysis.Positive.ClassicalRoots
