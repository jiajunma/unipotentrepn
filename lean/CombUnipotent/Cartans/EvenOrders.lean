import CombUnipotent.Cartans.EvenSigns

/-! # Comparing a full stabilizer with an inducing line before orientation restriction -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans
variable {B G : Type} {s r t u c d l : ℕ} {axial : Bool}

theorem mem_parts (g : Grouped (Fin t) (Fin u) (Fin c) (Fin d) (Fin l) (Fin s) (Fin r)) :
    (∃ x : Parts t u c d l s r, includeFactors x = g) ↔
      g • base (Fin t) (Fin u) (Fin c) (Fin d) (Fin l) = base _ _ _ _ _ := by
  rw [← MulAction.mem_stabilizer_iff,← CartanB.stabilizer]
  exact Iff.rfl


variable {e : B ⊕ G ≃ LayoutAxes t u c d l (s+r)}

/-- Comparison on grouped letters, prior to any restriction to the integral subgroup. -/
structure Standard (axial : Bool) (v : Packet s r e) (L : Line (Cross B G)) where
  chart : v.chart = 1
  data : v.data = base _ _ _ _ _
  small : L.K ≃* Parts t u c d l s r
  embed (x : L.K) : Wreath.block e (L.incl x) = incl (includeFactors (small x))
  sign (x : L.K) : CartanD.sign _ _ _ _ axial (includeFactors (small x)) = L.sign x

namespace Standard

variable {v : Packet s r e} {L : Line (Cross B G)} (D : Standard axial v L)

include D in
theorem stabilizer : v.Stab = L.incl.range := by
  ext w
  rw [Packet.returns_iff,MonoidHom.mem_range]
  simp only [Packet.Returns,D.data,D.chart,one_mul,mul_one]
  constructor
  · rintro ⟨g,hg,he⟩
    obtain ⟨x,rfl⟩ := (mem_parts g).mpr hg
    obtain ⟨y,rfl⟩ := D.small.surjective x
    exact ⟨y,Wreath.block_inj e ((D.embed y).trans he)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨includeFactors (D.small x),(mem_parts _).mp ⟨D.small x,rfl⟩,(D.embed x).symm⟩

def equiv : L.K ≃* v.Stab :=
  (MonoidHom.ofInjective L.inj).trans (MulEquiv.subgroupCongr D.stabilizer.symm)

theorem sign_eq (x : L.K) :
    CartanD.sign _ _ _ _ axial (v.conjugate (D.equiv x)) = L.sign x := by
  have he : v.conjugate (D.equiv x) = includeFactors (D.small x) := by
    apply incl_injective
    rw [v.conjugate_eq,D.chart,one_mul,inv_one,mul_one]
    exact D.embed x
  rw [he,D.sign]

include D in
theorem character [Fintype B] [Fintype G] :
    (v.orbitLine axial).induced.character = L.induced.character := by
  symm
  refine CrossAction.transport _ _ _ _ D.equiv.toEquiv 1 ?_ ?_
  · intro x
    rw [mul_one,one_mul]
    rfl
  · intro x
    rw [line_char,line_char]
    exact D.sign_eq x

end Standard

end BMSZ.Counting.CartanD
