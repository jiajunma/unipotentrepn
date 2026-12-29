import CombUnipotent.AC.Filtration
import CombUnipotent.Analysis.IntegralFockHamiltonian
import CombUnipotent.Analysis.IntegralPolarTwist

/-! # Algebraic Harish-Chandra modules in the classical matrix model

The compact group is the complex group, including all components of the cover.
The compact differential is tested on scalar matrix coefficients. This avoids a
choice of topology on an infinite-dimensional algebraic module.
-/

noncomputable section

namespace BMSZ.AC

open Module Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V X G : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [Group G] {Q : ClassicalSpace V} {s : Cover G Q}

def bracket (a b : Q.g) : Q.g :=
  ⟨a.val * b.val - b.val * a.val,by
    intro x y
    rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub,LinearMap.sub_apply,map_sub]
    change Q.B (a.val (b.val x)) y - Q.B (b.val (a.val x)) y +
      (Q.B x (a.val (b.val y)) - Q.B x (b.val (a.val y))) = 0
    rw [eq_neg_of_add_eq_zero_left (a.prop (b.val x) y),
      eq_neg_of_add_eq_zero_left (b.prop (a.val x) y),
      eq_neg_of_add_eq_zero_left (b.prop x (a.val y)),
      eq_neg_of_add_eq_zero_left (a.prop x (b.val y))]
    abel⟩

/-- Polynomial matrix coefficients on the two sheets, after twisting. The second
term allows the opposite central character. In the linear case it can be omitted. -/
def Rational (s : Cover G Q) (k : G → Module.End ℂ X) : Prop :=
  ∀ x : X, ∃ A B, Expression A ∧ Expression B ∧ ∀ g,
    s.vacuum g • k g x =
      A (Infinitesimal.point (s.rep g).toLinearMap) +
      s.vacuum g • B (Infinitesimal.point (s.rep g).toLinearMap)

/-- A linear group with a polynomial vacuum, or a double cover with its nontrivial
central element. The second alternative includes the metaplectic group at rank zero. -/
def Sheet (s : Cover G Q) : Prop :=
  (∃ p : Poly V, ∀ g, ev (s.rep g).toLinearMap p = s.vacuum g) ∨
  (∃ c : G, s.rep c = 1 ∧ s.vacuum c = -1 ∧ c*c = 1 ∧ ∀ g, c*g = g*c)

structure HC (s : Cover G Q) (X : Type*) [AddCommGroup X] [Module ℂ X] where
  K : G →* Module.End ℂ X
  D : Q.g →ₗ[ℂ] Module.End ℂ X
  lie : ∀ a b, D (bracket a b) = D a * D b - D b * D a
  cov : ∀ g (a : Q.g) x, K g (D a x) =
    D ⟨(s.rep g).conj a.val, Q.conj_mem_g (s.compact g).1 a.prop⟩ (K g x)
  reg : Rational s K
  diff : ∀ a : Q.k, ∃ c : ℂ → G, c 0 = 1 ∧ ContinuousAt (fun z ↦ s.vacuum (c z)) 0 ∧
    (∀ u : Coordinate V, HasDerivAt (fun z ↦ u (s.rep (c z)).toLinearMap) (u a.val) 0) ∧
    ∀ (x : X) (f : Module.Dual ℂ X),
      HasDerivAt (fun z ↦ f (K (c z) x)) (f (D ⟨a.val,(Q.mem_k.mp a.prop).1⟩ x)) 0

namespace HC

variable (M : HC s X)

def Stable (U : Submodule ℂ X) : Prop := ∀ g x, x ∈ U → M.K g x ∈ U

def Invariant (U : Submodule ℂ X) : Prop :=
  M.Stable U ∧ ∀ a x, x ∈ U → M.D a x ∈ U

abbrev Parts := {U : Submodule ℂ X // M.Invariant U}

structure FiniteLength : Prop where
  acc : WellFounded ((· > ·) : M.Parts → _ → Prop)
  dcc : WellFounded ((· < ·) : M.Parts → _ → Prop)

theorem compact_stable {U : Submodule ℂ X} (h : M.Stable U) (a : Q.k)
    {x : X} (hx : x ∈ U) : M.D ⟨a.val,(Q.mem_k.mp a.prop).1⟩ x ∈ U := by
  obtain ⟨c,_,_,_,hd⟩ := M.diff a
  apply (Submodule.Quotient.mk_eq_zero U).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  have e : (fun z ↦ (f.comp U.mkQ) (M.K (c z) x)) = fun _ ↦ 0 := by
    funext z
    rw [LinearMap.comp_apply,show U.mkQ (M.K (c z) x) = 0 from
      (Submodule.Quotient.mk_eq_zero U).mpr (h _ _ hx),map_zero]
  have hh := hd x (f.comp U.mkQ)
  rw [e] at hh
  exact hh.unique (hasDerivAt_const _ _)

variable [FiniteDimensional ℂ V]

def direction (Q : ClassicalSpace V) (u : Coordinate V) : Q.g :=
  ⟨(traceDirection Q u).val,(traceDirection Q u).prop.1⟩

/-- All noncompact directions occur, including when the matrix coordinate
polynomial ring uses redundant generators. -/
theorem direction_onto (Q : ClassicalSpace V) (a : Q.p) :
    ∃ u, direction Q u = ⟨a.val,a.prop.1⟩ := by
  let u : Coordinate V := (LinearMap.trace ℂ V).comp (LinearMap.mul ℂ _ a.val)
  have he : u.comp Q.p.subtype = (pairing Q).toDual (pairing_nondegenerate Q) a := by
    ext b
    rfl
  refine ⟨u,?_⟩
  simp only [direction,traceDirection,he,LinearEquiv.symm_apply_apply]

end HC
end BMSZ.AC
