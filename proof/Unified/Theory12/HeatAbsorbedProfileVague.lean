import Unified.Theory12.HeatAbsorbedProfileAudit
import Unified.Theory06.VagueTransform
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12
namespace HAP

variable {g u : ℝ → ℝ} {s t r δ M ε γ : ℝ} {I : Set ℝ}

open Theory06.Vague
variable {f : ℝ → ℝ} {A D : Set (ℝ → ℝ)}

theorem localCompact_of_localL1 (sub : A ⊆ D) (i : ∀ g ∈ D, LocallyIntegrable g volume)
    (c : ∀ u : ℕ → ℝ → ℝ, (∀ j, u j ∈ D) →
      ∃ g ∈ D, ∃ φ : ℕ → ℕ, StrictMono φ ∧ localL1 (u ∘ φ) g) : localCompact A := by
  intro n
  let cut (g : ℝ → ℝ) := (box n).indicator g
  have m : MeasurableSet (box n) := measurableSet_Icc
  have h : IsCompact (packed (cut '' D)) := by
    rw [isCompact_iff_isSeqCompact]
    intro a ha
    have e (j : ℕ) : ∃ g ∈ D, a j =ᵐ[volume] cut g := by
      obtain ⟨_,⟨g,hg,rfl⟩,hx⟩ := ha j
      exact ⟨g,hg,hx⟩
    choose u hu he using e
    obtain ⟨g,hg,φ,hφ,l⟩ := c u hu
    have p : Integrable (cut g) :=
      ((i _ hg).integrableOn_isCompact (show IsCompact (box n) from isCompact_Icc)).integrable_indicator m
    refine ⟨p.toL1 _,⟨_,mem_image_of_mem _ hg,p.coeFn_toL1⟩,φ,hφ,?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine (l n).congr fun j => ?_
    change (∫ x in box n, |u (φ j) x-g x|) = dist (a (φ j)) (p.toL1 _)
    rw [one_dist,← integral_indicator m]
    apply integral_congr_ae
    filter_upwards [he (φ j),p.coeFn_toL1] with x hx hy
    rw [hx,hy]
    by_cases b : x ∈ box n
    · simp only [cut,indicator_of_mem b]
    simp [cut,b]
  apply h.totallyBounded.subset
  rintro a ⟨g,hg,e⟩
  exact ⟨g,image_mono sub hg,e⟩

theorem dens_eq (i : Integrable g) : (dens i : Measure ℝ) = density g := rfl

theorem z_vague (γ : ℝ) (f g : ℝ → ℝ) (r : ℝ) :
    z γ f g r = transform γ (fun x => r*f x) g := rfl

theorem z_loc (h : Coeff γ f) (hr : 0 ≤ r) (p : positiveL1loc g) :
    positiveL1loc (z γ f g r) :=
  transform_loc (f:=fun x => r*f x) (g:=g) h.lt (continuous_const.mul h.cont) (fun x => mul_nonneg hr (h.nn x)) p

theorem z_contract (h : Coeff γ f) (hr : 0 ≤ r) (p : 0 ≤ᵐ[volume] g)
    (q : 0 ≤ᵐ[volume] u) :
    ∀ᵐ x ∂volume, z γ f g r x ∈ Icc 0 (g x) ∧ |z γ f g r x-z γ f u r x| ≤ |g x-u x| := by
  filter_upwards [p,q] with x hx hy
  have a := sub_pos.mpr h.lt
  have b := mul_nonneg a.le (mul_nonneg hr (h.nn x))
  change 0 ≤ g x at hx
  change 0 ≤ u x at hy
  exact ⟨absorb_le a b hx,absorb_contraction a (sub_le_self _ h.pos.le) b hx hy⟩

end HAP
end Unified.Theory12

#check Unified.Theory12.HAP.localCompact_of_localL1
#print axioms Unified.Theory12.HAP.localCompact_of_localL1
#check Unified.Theory12.HAP.dens_eq
#print axioms Unified.Theory12.HAP.dens_eq
#check Unified.Theory12.HAP.z_vague
#print axioms Unified.Theory12.HAP.z_vague
#check Unified.Theory12.HAP.z_loc
#print axioms Unified.Theory12.HAP.z_loc
#check Unified.Theory12.HAP.z_contract
#print axioms Unified.Theory12.HAP.z_contract
#check Unified.Theory06.Vague.density
#print axioms Unified.Theory06.Vague.density
#check Unified.Theory06.Vague.localL1
#print axioms Unified.Theory06.Vague.localL1
#check Unified.Theory06.Vague.transform
#print axioms Unified.Theory06.Vague.transform
#check Unified.Theory06.Vague.absorb_le
#print axioms Unified.Theory06.Vague.absorb_le
#check Unified.Theory06.Vague.absorb_contraction
#print axioms Unified.Theory06.Vague.absorb_contraction
#check Unified.Theory06.Vague.transform_loc
#print axioms Unified.Theory06.Vague.transform_loc
