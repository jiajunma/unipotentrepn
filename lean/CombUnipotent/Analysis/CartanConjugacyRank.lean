import CombUnipotent.Analysis.CartanConjugacyAverage

/-!
# Maximal rank among equivariant intertwiners
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Conjugacy

open RootDensity ClassicalSpace Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
    {a b : C.realGroup} {p : End ℂ V}

structure Compatible (a b : C.realGroup) (p : End ℂ V) : Prop where
  inter : ∀ v, p (a.val v) = b.val (p v)
  real : ∀ v, p (C.J v) = C.J (p v)
  grade : ∀ v, p (C.L v) = C.L (p v)

theorem Compatible.add {q : End ℂ V} (hp : Compatible a b p) (hq : Compatible a b q) :
    Compatible a b (p + q) := by
  constructor <;> intro v <;> simp [hp.inter,hq.inter,hp.real,hq.real,hp.grade,hq.grade]

theorem Compatible.kills {x y : V} (hp : Compatible a b p) (hy : p y = 0) (v : V) :
    p (average C x y v) = 0 := by
  simp only [average_apply,both_apply,map_add,map_smul,hp.grade,hp.real,hy,map_zero,
    smul_zero,add_zero]

theorem positive {n : ℕ} (D : PositiveDiagonal a n) {r : ℝ} {x : V}
    (hx : x ≠ 0) (he : a.val x = (r : ℂ) • x) : 0 < r := by
  by_contra hr
  apply hx
  apply D.b.repr.injective
  ext i
  change D.b.coord i x = _
  rw [D.coord_eigen he i (fun hi ↦ hr (hi ▸ D.pos i)),map_zero]
  rfl

variable [FiniteDimensional ℂ V]

theorem Compatible.reverse (hp : Compatible a b p)
    (ha : C.inverter * a * C.inverter⁻¹ = a⁻¹)
    (hb : C.inverter * b * C.inverter⁻¹ = b⁻¹) :
    Compatible b a (adj C p) :=
  ⟨adj_intertwines C (selfadjoint C ha) (selfadjoint C hb) hp.inter,
    adj_J C hp.real, adj_L C hp.grade⟩

def Optimal (a b : C.realGroup) (p : End ℂ V) :=
  ∀ q : End ℂ V, Compatible a b q →
    finrank ℂ (LinearMap.ker p) ≤ finrank ℂ (LinearMap.ker q)

omit [FiniteDimensional ℂ V] in
theorem optimize (a b : C.realGroup) :
    ∃ p : End ℂ V, Compatible a b p ∧ Optimal a b p := by
  classical
  let S (n : ℕ) := ∃ p : End ℂ V, Compatible a b p ∧ finrank ℂ (LinearMap.ker p) = n
  have h : ∃ n, S n := ⟨_,0,by constructor <;> simp,rfl⟩
  obtain ⟨p,hp,hn⟩ := Nat.find_spec h
  refine ⟨p,hp,fun q hq ↦ ?_⟩
  rw [hn]
  exact Nat.find_min' h ⟨q,hq,rfl⟩

theorem improve {q : End ℂ V} {x : V} (hx : p x = 0) (hq : q x ≠ 0)
    (hr : ∀ v, adj C p (q v) = 0) :
    finrank ℂ (LinearMap.ker (p + q)) < finrank ℂ (LinearMap.ker p) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (fun z hz ↦ ?_) ?_
  · rw [LinearMap.mem_ker,LinearMap.add_apply] at hz
    by_contra h
    have ht : p z ≠ 0 := h
    have he := adj_right C p z (q z)
    rw [hr] at he
    have hqz : q z = -p z := eq_neg_of_add_eq_zero_right hz
    rw [hqz] at he
    simp [ClassicalSpace.h] at he
    exact hnz C ht he
  · intro h
    have hz := LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr hx))
    rw [LinearMap.add_apply,hx,zero_add] at hz
    exact hq hz

theorem exclude (hp : Compatible a b p) (hopt : Optimal a b p)
    (ha : C.inverter * a * C.inverter⁻¹ = a⁻¹)
    (hb : C.inverter * b * C.inverter⁻¹ = b⁻¹)
    {x y : V} {r : ℝ} (hr : 0 < r)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hpx : p x = 0) (hpy : adj C p y = 0)
    (hex : a.val x = (r : ℂ) • x) (hey : b.val y = (r : ℂ) • y)
    (hh : C.h x (C.L x) = 0 ∨ ∃ c : ℂ, C.S x = c • x ∧ C.S y = c • y) : False := by
  have hh' := hp.reverse ha hb
  have key (w : V) (hw : adj C p w = 0) (he : b.val w = (r : ℂ) • w)
      (hn : average C x w x ≠ 0) : False := by
    have hq : Compatible a b (average C x w) :=
      ⟨average_inter C ha hb hr hex he,average_J C x w,average_L C x w⟩
    exact (improve hpx hn (hh'.kills hw)).not_ge (hopt _ (hp.add hq))
  rcases average_ne C x y (both_nonzero C hx hy hh) with h|h
  · exact key y hpy hey h
  · refine key _ ?_ ?_ h
    · rw [map_smul,hpy,smul_zero]
    · rw [map_smul,hey,smul_comm]

end BMSZ.Analysis.Polar.Conjugacy
