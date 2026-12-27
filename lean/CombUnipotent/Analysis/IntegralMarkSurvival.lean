import CombUnipotent.Analysis.IntegralMarkReading

/-! # The orthogonal stabilizer kernel kills exactly a negatively marked deletion -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}

theorem det_form (B : LinearMap.BilinForm ℂ V) (h : B.Nondegenerate)
    (hb : ∀ x y, B (g x) (g y) = B x y) :
    LinearMap.det g.toLinearMap = 1 ∨ LinearMap.det g.toLinearMap = -1 := by
  let u := B.toDual h
  have ht : g.toLinearMap.dualMap ∘ₗ (u.toLinearMap ∘ₗ g.toLinearMap ∘ₗ u.symm.toLinearMap) =
      LinearMap.id := by
    ext x y
    obtain ⟨x,rfl⟩ := u.surjective x
    simp only [comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,id_apply,
      dualMap_apply]
    exact hb x y
  have he := congrArg LinearMap.det ht
  rw [det_comp,det_dualMap,det_conj,det_id] at he
  exact mul_self_eq_one_iff.mp he

def Survives (s : Cover G D) (f : V →ₗ[ℂ] W) (χ : G → ℂ) :=
  ∀ l : s.stabilizer f, s.vacuum l.val * χ l.val = 1

variable (r : Reading s (C.momentRight D f) E η χ)
  (v : Vacuum s t γ w z η ν) (hc : γ = .C ∨ γ = .M)
  (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
  (hk : ker f = ker (C.momentLeft D f)) (hD : D.d = 1)

include hd hf hk hD in
theorem removed_det (m : s.Matches t f i k) (ha : a*a = 1) :
    detOn (s.rep i) (removed C D f a) = 1 ∨ detOn (s.rep i) (removed C D f a) = -1 := by
  let A := removed C D f a
  have h : (D.B.restrict A).Nondegenerate := by
    constructor
    · intro x hx
      exact Subtype.ext (deleted_nondegenerate hd hf hk hD ha _ x.prop
        (fun y hy ↦ (reflexive D) _ _ (hx ⟨y,hy⟩)))
    · intro x hx
      exact Subtype.ext (deleted_nondegenerate hd hf hk hD ha _ x.prop
        (fun y hy ↦ hx ⟨y,hy⟩))
  rw [(m.stable_removed a).det]
  exact det_form _ h (fun x y ↦ (s.compact i).1 x.val y.val)

include hd hf hk hD r in
theorem removed_power (h : PositiveDeletion C D f E) (m : s.Matches t f i k)
    (ha : a = 1 ∨ a = -1) :
    detOn (s.rep i) (removed C D f a) ^ r.power 0 a = 1 := by
  by_cases hn : 0 < finrank ℂ (removed C D f a)
  · rcases removed_det hd hf hk hD m (show a*a = 1 by rcases ha with rfl|rfl <;> simp)
      with ht|ht
    · rw [ht,one_zpow]
    rw [ht,r.marked 0 a (by simpa using hD) ha,h a ha hn]
  have ht : removed C D f a = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hu : detOn (s.rep i) (removed C D f a) = 1 := by
    apply detOn_id
    intro x hx
    rw [ht,Submodule.mem_bot] at hx
    rw [hx,map_zero]
  rw [hu,one_zpow]

include hd hf hk hD r v hc in
theorem survives_cm (hε : D.ε = 1) : Survives s f χ ↔ PositiveDeletion C D f E := by
  constructor
  · intro h a ha hn
    obtain ⟨l,hl⟩ := deleted_probe hd hf hk hD hε s t ha hn
    have h' := h l
    obtain ⟨h₁,h₂⟩ := v.inactive_cm hc l.val
    rwa [h₁,r.probe hl (by simpa using hD),h₂,one_mul,one_mul] at h'
  · intro h l
    have m := s.stabilizer_matches t l
    obtain ⟨h₁,h₂⟩ := v.inactive_cm hc l.val
    have hr := deleted_rows hd hf hk s t l
    rw [h₁,r.one_row m.source_rows 0 (fun n hn b ↦ by rw [hr,ite_eq_right hn]),h₂,
      hr,hr,ite_eq_left rfl,ite_eq_left rfl,
      removed_power r hd hf hk hD h m (.inl rfl),
      removed_power r hd hf hk hD h m (.inr rfl),one_mul,one_mul,one_mul]

end BMSZ.ClassicalSpace.PolarOrbit
