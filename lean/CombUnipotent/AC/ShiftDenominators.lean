import CombUnipotent.AC.SymbolOperator

/-! # Remove shift torsion of arbitrary order one step at a time -/

noncomputable section
namespace BMSZ.AC.Filtered
open Module
open scoped Classical

variable {k X Y Z : Type} [CommRing k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  {F : Levels k X} {G : Levels k Y} {J : Levels k Z}

variable {B : Type} [CommRing B] [Module B F.Gr] [Module B G.Gr]

namespace Arrow

variable (i : Arrow J F) (d : Arrow F G) (S : Submonoid B)

/-- Every symbol cycle becomes a boundary after some multiplication.
The denominator can depend on the cycle. -/
def Clears : Prop := ∀ c : d.gr.ker, ∃ s : S, (s : B) • c.val ∈ i.gr.range

variable (h : ∀ x, d.base (i.base x) = 0)
  (ha : ∀ s : S, Nonempty (d.Lifts (s : B))) (hc : Clears i d S)

include h ha hc in
theorem lower_order (u : G.rees) (hu : G.shift u ∈ d.lift.range) :
    ∃ (s : S) (a : d.Lifts (s : B)), a.right u ∈ d.lift.range := by
  obtain ⟨z,hz⟩ := hu
  have he : F.symbol z ∈ d.gr.ker := by
    rw [LinearMap.mem_ker,gr_symbol,hz,G.symbol_shift]
  let c : d.gr.ker := ⟨_,he⟩
  obtain ⟨s,hs⟩ := hc c
  obtain ⟨a⟩ := ha s
  have hr := a.kill_residue i h c hs
  rw [d.residue_apply c z u rfl hz] at hr
  change d.lift.range.mkQ (a.right u) = 0 at hr
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hr
  exact ⟨s,a,hr⟩

include h ha hc in
theorem clear_power (n : ℕ) (x : G.rees) (hx : (G.shift ^ n) x ∈ d.lift.range) :
    ∃ s : S, (s : B) • G.symbol x ∈ d.gr.range := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    obtain ⟨z,hz⟩ := hx
    refine ⟨1,F.symbol z,?_⟩
    rw [gr_symbol,hz,Submonoid.coe_one,one_smul]
    rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp] at hx
    obtain ⟨s,a,hs⟩ := lower_order i d S h ha hc _ hx
    rw [a.right_power] at hs
    obtain ⟨r,hr⟩ := ih _ hs
    refine ⟨r*s,?_⟩
    rw [Submonoid.coe_mul,mul_smul,← a.right_symbol]
    exact hr

theorem lift_to_saturation (v : G.Gr) (hv : d.projection.gr v = 0) :
    ∃ x : G.rees, G.symbol x = v ∧ x ∈ Rees.saturation G.shift d.lift.range := by
  obtain ⟨z,rfl⟩ := G.symbol_onto v
  rw [gr_symbol,d.image.symbol_eq_zero] at hv
  obtain ⟨w,hw⟩ := hv
  obtain ⟨y,rfl⟩ := d.projection_onto w
  refine ⟨z-G.shift y,by rw [map_sub,G.symbol_shift,sub_zero],?_⟩
  rw [← d.image_kernel,LinearMap.mem_ker,map_sub,d.projection.lift_shift,hw,sub_self]

include h ha hc in
theorem symbol_kernel (v : G.Gr) (hv : d.projection.gr v = 0) :
    ∃ s : S, (s : B) • v ∈ d.gr.range := by
  obtain ⟨x,rfl,hx⟩ := d.lift_to_saturation v hv
  obtain ⟨n,hn⟩ := (Rees.saturation_mem _ _ d.shift_stable x).1 hx
  exact clear_power i d S h ha hc n x hn

end Arrow

end BMSZ.AC.Filtered
