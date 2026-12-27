import CombUnipotent.Theory.TowerCharacter

/-! # Pulling a tower character back to the prescribed real form -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

variable {S A : Stage} {T : Tower} {C : Charts T} {s : Kind} {z : Signs} {a : T.A}

/-- The compact subgroup sees the full component group, even for a
cover. The positive factor is a square and the remaining discrepancy
between the lifts lies in the compact kernel. -/
theorem compact_times_square (S : Stage) (g : S.G) :
    ∃ (k : S.native.K) (b : S.G), g = k.val * (b*b) := by
  obtain ⟨k,p,hk,he,_,_,hd,_⟩ :=
    S.space.polar_decomposition (S.matrix.rep (S.native.cover.proj g))
  obtain ⟨d⟩ := hd 1
  obtain ⟨b,hb⟩ := S.native.cover.onto (S.matrix.rep.symm (d.power (1/2)))
  have hm : g * (b*b)⁻¹ ∈ S.native.K := by
    change S.native.cover.proj _ ∈ S.matrix.compact
    rw [S.matrix.mem_compact,map_mul S.native.cover.proj,map_inv S.native.cover.proj,
      map_mul S.native.cover.proj,hb,map_mul,map_inv,map_mul,
      S.matrix.rep.apply_symm_apply,d.power_square,he,mul_inv_cancel_right]
    exact hk
  exact ⟨⟨_,hm⟩,b,(inv_mul_cancel_right _ _).symm⟩

theorem compact_quadratic {χ ψ : S.G →* ℂ} (hc : ∀ g, χ g * χ g = 1)
    (hp : ∀ g, ψ g * ψ g = 1) (hk : ∀ k : S.native.K, χ k.val = ψ k.val) :
    ∀ g, χ g = ψ g := by
  intro g
  obtain ⟨k,b,rfl⟩ := compact_times_square S g
  rw [map_mul,map_mul,hc,map_mul,map_mul,hp,hk]

/-- Reindex the same fixed model by the combinatorial signature. -/
structure Position (C : Charts T) (S : Stage) (s : Kind) (z : Signs) : Prop where
  valid : background S ∈ C.models
  kind : S.sig.kind = s
  sign : S.signs = z

namespace Position
variable (u : Position C S s z)

include u in
def group : S.G ≃* T.G s z := by
  rw [← u.kind,← u.sign]
  exact C.coords (S := background S) u.valid

theorem presents {X : Smooth S} :
    C.Presents X a ↔ a ∈ T.cw s z ∧
      ∃ i : X.E ≃L[ℂ] (T.rep s z a).V,
        ∀ g x, i (X.π g x) = (T.rep s z a).act (u.group g) (i x) := by
  obtain ⟨h,rfl,rfl⟩ := u
  constructor
  · rintro ⟨_,ha,i,hi⟩
    refine ⟨ha,i.e,fun g x ↦ ?_⟩
    rw [i.comm,hi]; rfl
  · rintro ⟨ha,i,hi⟩
    exact ⟨h,ha,⟨C.coords (S := background S) h,i,hi⟩,rfl⟩

theorem twist {X : Smooth S} (p : C.Presents X a) (d : CharacterOp T s z)
    (hχ : ∀ g, d.χ (u.group g) = S.det g) :
    C.Presents (FinalTwist.twist X) (d.perm a) := by
  obtain ⟨ha,i,hi⟩ := u.presents.mp p
  let j := d.model a ha
  refine u.presents.mpr ⟨(d.cw _).mp ha,i.trans j.e,fun g x ↦ ?_⟩
  change X.E at x
  change j.e (i (S.det g • X.π g x)) = _
  rw [map_smul,hi,← hχ,j.comm]
  rfl

end Position

end BMSZ.Theory
