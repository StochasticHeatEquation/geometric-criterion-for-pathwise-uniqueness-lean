import Unified.L15Boundary.LiteralReturn

/-! A two-sided return law from one actual solution fixes the exponent in
the full boundary theorem. No spectral uniqueness assumption is needed. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal Topology
noncomputable section

namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law

variable {K : Law} {Φ : FM → ℝ} {α γ ρ η : ℝ}
open Unified.Theory14

theorem return_order {a b c C h₀ : ℝ} (hs : 0 < h₀) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ x : ℝ, 0 < x → x ≤ h₀ → c * x^a ≤ C * x^b) : b ≤ a := by
  by_contra! gt
  have e : 0 < b-a := sub_pos.mpr gt
  let x : ℝ := min h₀ ((c / (2*C)) ^ (b-a)⁻¹)
  have hx : 0 < x := by unfold x; positivity
  have bound : x ^ (b-a) ≤ c / (2*C) := by
    calc
      _ ≤ ((c / (2*C)) ^ (b-a)⁻¹) ^ (b-a) :=
        Real.rpow_le_rpow hx.le (min_le_right _ _) e.le
      _ = _ := Real.rpow_inv_rpow (by positivity) e.ne'
  have less : C * x ^ (b-a) < c := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 2*C)).mp bound
    nlinarith
  have low := h x hx (min_le_left _ _)
  have eq : x^b = x^(b-a) * x^a := by
    rw [← Real.rpow_add hx,sub_add_cancel]
  rw [eq,← mul_assoc] at low
  exact (not_lt.mpr low) (mul_lt_mul_of_pos_right less (by positivity))

theorem return_unique (single : SomeReturn.{v} α γ η)
    (all : ReturnExponent.{v} α γ ρ) : η = ρ := by
  obtain ⟨S,m,Q,ip,G,rc,fc,Y,z,sol,c,C,h₀,hc,ord,hs,small,tests⟩ := single
  obtain ⟨d,D,hd,hD,bounds⟩ := all
  refine le_antisymm (return_order hs hd (hc.trans_le ord) ?_)
    (return_order hs hc hD ?_)
  · intro h pos tiny
    exact (bounds sol h pos (tiny.trans small.le)).1.trans (tests h pos tiny).2
  · intro h pos tiny
    exact (tests h pos tiny).1.trans (bounds sol h pos (tiny.trans small.le)).2

theorem dimension_at_return (law : Local17.Physical.actualLaw.{v} K α γ)
    (spectrum : ∃ ρ Φ, Spectrum K (scaling α γ) ρ Φ)
    (single : SomeReturn.{v} α γ η) :
    η ∈ Ioo (0:ℝ) (1/2) ∧ ReturnExponent.{v} α γ η ∧ BoundaryExponent.{v} α γ η := by
  obtain ⟨ρ,Φ,sp⟩ := spectrum
  obtain ⟨hp,hu,_,_,ret,dim⟩ := dimension_of_spectrum law sp
  rw [return_unique single ret]
  exact ⟨⟨hp,hu⟩,ret,dim⟩

theorem unique_dimension_exponent (law : Local17.Physical.actualLaw.{v} K α γ)
    (sp : Spectrum K (scaling α γ) ρ Φ) :
    ∃! η : ℝ, η ∈ Ioo (0:ℝ) (1/2) ∧ SomeReturn.{v} α γ η ∧
      BoundaryExponent.{v} α γ η := by
  obtain ⟨hp,hu,_,_,ret,dim⟩ := dimension_of_spectrum law sp
  exact ⟨ρ,⟨⟨hp,hu⟩,some_return law ret,dim⟩,fun _ h => return_unique h.2.1 ret⟩

end SHEUnified.BoundaryFive
