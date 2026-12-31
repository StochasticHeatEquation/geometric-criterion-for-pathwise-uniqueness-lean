import Unified.Local20.UniformOffBoxScalar
open Filter Set MeasureTheory Unified SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ

def windowHeatSet (ν : FM) : Set ℝ :=
  {e | ∃ r ∈ Ioc (0:ℝ) 1, ∃ y : ℝ, |y| ≤ 1/2 ∧
    e = ∫ z, heatKernel (400+r) (y-z) ∂(ν : Measure ℝ)}

def windowHeatSup (ν : FM) : ℝ := sSup (windowHeatSet ν)

theorem windowHeatSup_le (ν : FM) : windowHeatSup ν ≤ mixedFactor*mixedMoment ν := by
  apply csSup_le
  · exact ⟨_,1,by norm_num,0,by norm_num,rfl⟩
  · rintro e ⟨r,hr,y,hy,rfl⟩
    exact heatMixed ν ⟨hr.1.le,hr.2⟩ hy

theorem heatMoment_wide_compare (ν : FM) :
    heatMoment ν 1 ≤ Real.sqrt (256*402) * heatMoment ν (256*402) := by
  unfold heatMoment
  rw [← integral_const_mul]
  have i : Integrable (fun z => heatKernel (256*402) z) (ν : Measure ℝ) :=
    (HeatStart.slice_integrable ν (by norm_num : (0:ℝ) < 256*402) 0).congr
      (ae_of_all _ fun z => by simp only [zero_sub,heatKernel_neg])
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => heatKernel_nonneg _ _)
    (i.const_mul _) (ae_of_all _ fun z => ?_)
  have e := kernelCompare (s := 1) (t := 256*402) zero_lt_one (by norm_num) z
  rwa [Real.sqrt_one,div_one] at e

theorem mixed_to_wide_uniform {A B : ℝ} (pA : 0 < A) (pB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧
      (∀ ν : FM, ∀ E : ℝ, E ≤ A*mixedMoment ν → E ≤ B*(1+heatMoment ν 1)^(-10:ℝ) →
        E ≤ C*wide (256*402) ν) ∧
      ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
        ∀ ν : FM, ∀ E : ℝ, E ≤ A*mixedMoment ν → E ≤ B*(1+heatMoment ν 1)^(-10:ℝ) →
          ¬ inBox L ν → E ≤ ε*wide (256*402) ν := by
  obtain ⟨C,pC,g,l⟩ := off_box_scalar pA pB (show 0 < Real.sqrt (256*402) by positivity)
  refine ⟨C,pC,?_,?_⟩
  · intro ν E sm lg
    exact g _ _ _ (heatMomentNonneg ν 1) (heatMomentNonneg ν _) (heatMoment_wide_compare ν) sm lg
  · intro ε pe
    obtain ⟨L₀,pL₀,th⟩ := l ε pe
    refine ⟨L₀,pL₀,?_⟩
    intro L hL ν E sm lg off
    have h : heatMoment ν 1 < 1/L ∨ L < heatMoment ν (256*402) := by
      by_contra n
      push_neg at n
      exact off n
    exact th L hL _ _ _ (heatMomentNonneg ν 1) (heatMomentNonneg ν _) sm lg h

end Unified.Local18
#print axioms Unified.Local18.mixed_to_wide_uniform
