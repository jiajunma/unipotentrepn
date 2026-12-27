import CombUnipotent.Theory.TypeAPacketPhase

/-! # The actual Levi map on the determinant double cover -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open Covariant.Signature GoodUnitary InducedUnitary MeasureTheory

namespace Witt.Chart
variable {b : DualPart} {pq rs : Signs} {cv : Bool} (D : Chart b pq rs)
  {G H : Type} [Group G] [Group H]
  (e : G ≃* group (cv,pq)) (f : H ≃* group (cv,rs))

def lifted : Subgroup G := D.Q.comap (Opposition.project e)

def under : D.lifted e →* D.Q := (Opposition.project e).subgroupComap D.Q

/-- The extra phase on a general linear matrix is present only on the cover. -/
def phaseGL (cv : Bool) (b : DualPart) : GLc b →* ℂˣ :=
  if cv then angular b else 1

def total : D.lifted e →* ℂˣ :=
  (MonoidHom.snd _ _).comp ((group _).subtype.comp
    (e.toMonoidHom.comp (D.lifted e).subtype))

def smallPhase : D.lifted e →* ℂˣ :=
  D.total e / ((phaseGL cv b).comp (D.linear.comp (D.under e)))

theorem phase_formula (q : D.lifted e) :
    (D.smallPhase e q : ℂ) = scalar _ (e q.val) / (phaseGL cv b (D.linear (D.under e q)) : ℂ) :=
  Units.val_div_eq_div_val _ _

theorem phase_valid (q : D.lifted e) :
    Phase (cv,rs) (projection (false,rs) (D.residual (D.under e q))) (D.smallPhase e q) := by
  have ht := phase_eq (e q.val)
  have hd : (projection _ (e q.val)).det =
      (angular b (D.linear (D.under e q)) : ℂ) ^ 2 *
        (projection (false,rs) (D.residual (D.under e q))).det :=
    D.determinant (D.under e q)
  rw [D.phase_formula]
  unfold Phase
  cases cv with
  | false =>
    change scalar _ (e q.val) = 1 at ht
    simp [phaseGL,ht]
  | true =>
    change scalar _ (e q.val) ^ 2 = _ at ht
    change (_ / (angular b (D.linear (D.under e q)) : ℂ)) ^ 2 = _
    rw [div_pow,ht,hd]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (Units.ne_zero _))

def smaller : D.lifted e →* group (cv,rs) where
  toFun q := ⟨((D.residual (D.under e q)).val.1,D.smallPhase e q),
    form_preserved (D.residual (D.under e q)),D.phase_valid e q⟩
  map_one' := by
    apply group_ext
    · change projection (false,rs) (D.residual (D.under e 1)) = _
      rw [map_one,map_one,map_one,map_one]
    · change (D.smallPhase e 1 : ℂ) = _
      rw [map_one,map_one]
      rfl
  map_mul' q r := by
    apply group_ext
    · change projection (false,rs) (D.residual (D.under e (q * r))) = _
      rw [map_mul,map_mul,map_mul,map_mul]
      rfl
    · change (D.smallPhase e (q * r) : ℂ) = _
      rw [map_mul,map_mul,Units.val_mul]
      rfl

def levi : D.lifted e →* GLc b × H :=
  (D.linear.comp (D.under e)).prod (f.symm.toMonoidHom.comp (D.smaller e))

theorem levi_apply (q : D.lifted e) :
    D.levi e f q = (D.linear (D.under e q),f.symm (D.smaller e q)) := rfl

theorem central (hc : cv = true) : ∃ q : D.lifted e, q.val = e.symm (signPoint cv pq) ∧
    D.levi e f q = (1,f.symm (signPoint cv rs)) := by
  subst cv
  have hx : Opposition.project e (e.symm (centerSign pq)) = 1 := by
    change Opposition.forget _ (e (e.symm (centerSign pq))) = _
    rw [e.apply_symm_apply,projected]
  let q : D.lifted e := ⟨e.symm (centerSign pq),
    show Opposition.project e (e.symm (centerSign pq)) ∈ D.Q from hx.symm ▸ D.Q.one_mem⟩
  have hq : D.under e q = 1 := Subtype.ext hx
  have hz : D.smaller e q = centerSign rs := by
    apply group_ext
    · change projection (false,rs) (D.residual (D.under e q)) = 1
      rw [hq,map_one,map_one]
    · change (D.smallPhase e q : ℂ) = -1
      rw [phase_formula,hq,map_one,map_one]
      change scalar _ (e (e.symm (centerSign pq))) / (1 : ℂ) = -1
      rw [e.apply_symm_apply,phase,div_one]
  exact ⟨q,rfl,by rw [levi_apply,hq,map_one,hz]; rfl⟩

variable [TopologicalSpace G] {K : Subgroup G} [MeasurableSpace K]
  {dk : Measure K} {A : Decomposition (D.lifted e) dk}
  {X : Action (GLc b)} {Y : Action H} {Z : Action G}

theorem signs (S : Sections A (tensor X Y) Z) (hel : S.levi = D.levi e f) :
    LeviSign e f S := by
  intro hc
  rw [hel]
  exact D.central e f hc

theorem genuine (S : Sections A (tensor X Y) Z) (hel : S.levi = D.levi e f)
    (hy : (unitary f).Genuine Y) : (unitary e).Genuine Z :=
  induced_genuine e f S (D.signs e f S hel) hy

end Witt.Chart

end BMSZ.Theory.TypeAPacket
