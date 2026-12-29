import CombUnipotent.Annihilator.Foundations

/-!
# Generalized central characters and projections

The central projections on the complexified simple basis follow from the
definition of a generalized character. Simplicity of the differentiated
action is unnecessary.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module BMSZ.Theory
open scoped Classical

namespace Generalized
variable {R : Type} [Ring R] [Algebra ℂ R] {M : Fibre R}
  {χ ψ : TypeAPacket.Character R}

theorem nilpotent (h : Generalized χ M) (z : Subalgebra.center ℂ R) (hz : χ z = 0)
    (v : M.V) : ∃ n : ℕ, M.d (z.val ^ n) v = 0 := by
  obtain ⟨n,_,hn⟩ := h v
  have hp := hn (List.replicate n z) (List.length_replicate ..)
    (fun _ hx ↦ (List.mem_replicate.mp hx).2.symm ▸ hz)
  exact ⟨n,by simpa [List.map_replicate,List.prod_replicate] using hp⟩

theorem eigen (h : Generalized χ M) (live : Nontrivial M.V)
    (z : Subalgebra.center ℂ R) : ∃ v : M.V, v ≠ 0 ∧ M.d z.val v = χ z • v := by
  let r := z - algebraMap ℂ (Subalgebra.center ℂ R) (χ z)
  have hr : χ r = 0 := by simp [r]
  suffices ∃ v : M.V, v ≠ 0 ∧ M.d r.val v = 0 by
    obtain ⟨v,hv,h⟩ := this
    refine ⟨v,hv,?_⟩
    change M.d (z.val - algebraMap ℂ R (χ z)) v = 0 at h
    rw [map_sub,LinearMap.sub_apply,M.d.commutes,sub_eq_zero] at h
    exact h
  by_contra! hn
  have inh (n : ℕ) (v : M.V) (hv : v ≠ 0) : M.d (r.val ^ n) v ≠ 0 := by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ',map_mul,mul_apply_eq_comp]
      exact hn _ ih
  obtain ⟨v,hv⟩ := @exists_ne _ live (0 : M.V)
  obtain ⟨n,he⟩ := h.nilpotent r hr v
  exact inh n v hv he

theorem unique (h : Generalized χ M) (h' : Generalized ψ M) (live : Nontrivial M.V) :
    χ = ψ := by
  apply AlgHom.ext
  intro z
  obtain ⟨v,hv,he⟩ := h.eigen live z
  let r := z - algebraMap ℂ (Subalgebra.center ℂ R) (ψ z)
  have hr : ψ r = 0 := by simp [r]
  have ha : M.d r.val v = (χ z - ψ z) • v := by
    change M.d (z.val - algebraMap ℂ R (ψ z)) v = _
    rw [map_sub,LinearMap.sub_apply,M.d.commutes,he,sub_smul]
    rfl
  have hp (n : ℕ) : M.d (r.val ^ n) v = (χ z - ψ z) ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',map_mul,mul_apply_eq_comp,ih,map_smul,ha,smul_smul,pow_succ]
  obtain ⟨n,hn⟩ := h'.nilpotent r hr v
  rw [hp] at hn
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hn).resolve_right hv))

end Generalized


namespace Products
variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I : Type} (M : I → Fibre D.U) (χ : TypeAPacket.Character D.U)

/-- Select the simple basis vectors of a fixed generalized character. -/
def project : KGroup I →ₗ[ℂ] KGroup I :=
  (irrBasis I).constr ℂ fun i ↦ if Generalized χ (M i) then irrBasis I i else 0

theorem project_apply (i : I) :
    project M χ (irrBasis I i) = if Generalized χ (M i) then irrBasis I i else 0 := by
  simp [project]

theorem project_keep : ∀ x ∈ block M χ, project M χ x = x := by
  intro x hx
  change x ∈ Submodule.span ℂ (irrBasis I '' {i | Generalized χ (M i)}) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    rw [project_apply,ite_eq_left (show Generalized χ (M i) from hi)]
  | zero => exact map_zero _
  | add x y _ _ h k => rw [map_add,h,k]
  | smul a x _ h => rw [map_smul,h]

theorem project_kill (live : ∀ i, Nontrivial (M i).V)
    {ψ : TypeAPacket.Character D.U} (h : χ ≠ ψ) : ∀ x ∈ block M ψ, project M χ x = 0 := by
  intro x hx
  change x ∈ Submodule.span ℂ (irrBasis I '' {i | Generalized ψ (M i)}) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    rw [project_apply,ite_eq_right (fun hn ↦ h (hn.unique hi (live i)))]
  | zero => exact map_zero _
  | add x y _ _ h k => rw [map_add,h,k,add_zero]
  | smul a x _ h => rw [map_smul,h,smul_zero]

end Products

variable {D : LieData} {B : Flag D} {R : B.Roots}

/-- Choose normalized infinitesimal characters by the centre action on
dominant or nondominant Verma modules at all weights. -/
structure Central (R : B.Roots) where
  χ : B.Weight → TypeAPacket.Character D.U
  on_verma : ∀ ν, R.CharacterAt ν (χ ν)

/-- The orbit part of the Harish-Chandra isomorphism, including singular
and nonintegral characters. -/
def CentreOrbits (R : B.Roots) : Prop :=
  ∀ c : Central R, ∀ μ ν, c.χ μ = c.χ ν ↔ ∃ w : R.weyl, w.val μ = ν

/-- The centre theorem supplies characters, uniqueness and separation. -/
def CentreTheorem (R : B.Roots) : Prop :=
  (∀ μ, ∃! χ, R.CharacterAt μ χ) ∧ CentreOrbits R

/-- Root system facts needed to choose and separate weights. This is
independent of the representation modules and the central character. -/
structure RootGeometry (R : B.Roots) : Prop where
  finite : Finite R.weyl
  free (μ : B.Weight) : R.RegularWeight μ → Function.Injective (fun w : R.weyl ↦ w.val μ)
  regular : R.RegularWeight (∑ α ∈ R.positive, α)
  dominant (lam : B.Weight) : ∃ q ∈ R.rootLattice,
    R.RegularWeight (lam + q) ∧ R.DominantWeight (lam + q)
  root_stabilizer (lam : B.Weight) (w : R.weyl) :
    w.val lam - lam ∈ R.rootLattice → w ∈ R.integralGroup lam

/-- Existence of an actual system of normalized characters follows by
choice independently of all module labels. -/
def CentreTheorem.system (h : CentreTheorem R) : Central R where
  χ μ := (h.1 μ).exists.choose
  on_verma μ := (h.1 μ).exists.choose_spec

namespace Flag.Roots.Lattice
variable (Q : R.Lattice) (lam : B.Weight)

theorem shift (w : Q.stabilizer lam) (q : Q.Q) :
    lam + ((Q.action lam).act w q).val = w.val.val (lam + q.val) := by
  change lam + (w.val.val (lam + q.val) - lam) = _
  abel

theorem shift_iff (c : Central R) (hc : CentreOrbits R) (p q : Q.Q) :
    c.χ (lam+p.val) = c.χ (lam+q.val) ↔ ∃ w, (Q.action lam).act w p = q := by
  rw [hc]
  constructor
  · rintro ⟨w,hw⟩
    have h : w ∈ Q.stabilizer lam := by
      have hx := Q.Q.sub_mem q.prop (Q.stable w _ p.prop)
      change w.val lam - lam ∈ Q.Q
      rw [map_add] at hw
      rwa [show q.val - w.val p.val = w.val lam - lam by
        calc
          _ = lam + q.val - w.val p.val - lam := by abel
          _ = _ := by rw [← hw,add_sub_cancel_right]] at hx
    refine ⟨⟨w,h⟩,Subtype.ext (add_left_cancel (a := lam) ?_)⟩
    exact (Q.shift lam _ _).trans hw
  · rintro ⟨w,rfl⟩
    exact ⟨w.val,(Q.shift lam w p).symm⟩

end Flag.Roots.Lattice

end BMSZ.Counting.Continuation.AV
