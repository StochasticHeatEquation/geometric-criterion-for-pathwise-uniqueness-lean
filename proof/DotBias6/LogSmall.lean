import DotBias6.LogGap
import DotBias6.LogWeight
open Theory05.Walsh Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6.LogGrid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q U b V c : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {C D a : ℝ} {x y : Ω → ℝ}


def Small (P : Measure Ω) (f : ℕ → Ω → ℝ) :=
  (∀ k, Integrable (f k) P) ∧ Tendsto (fun k => ∫ ω, |f k ω| ∂P) atTop (𝓝 0)

variable {f g : ℕ → Ω → ℝ}
theorem Small.sub (hf : Small P f) (hg : Small P g) :
    Small P (fun k ω => f k ω - g k ω) := by
  have hh := hf.2.add hg.2
  rw [add_zero] at hh
  refine ⟨fun k => (hf.1 k).sub (hg.1 k),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun k => ?_)⟩
  rw [← integral_add (hf.1 k).abs (hg.1 k).abs]
  exact integral_mono ((hf.1 k).sub (hg.1 k)).abs ((hf.1 k).abs.add (hg.1 k).abs)
    (fun ω => abs_sub ..)

theorem Small.neg (hf : Small P f) : Small P (fun k ω => -f k ω) :=
  ⟨fun k => (hf.1 k).neg,by simpa only [abs_neg] using hf.2⟩

theorem Small.add (hf : Small P f) (hg : Small P g) :
    Small P (fun k ω => f k ω + g k ω) := by
  simpa only [sub_neg_eq_add] using hf.sub hg.neg

theorem Small.half (hf : Small P f) : Small P (fun k ω => f k ω / 2) := by
  refine ⟨fun k => (hf.1 k).div_const 2,?_⟩
  simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2), integral_div,zero_div] using
    hf.2.div_const 2

theorem Small.integral (hf : Small P f) :
    Tendsto (fun k => ∫ ω, f k ω ∂P) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hf.2
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=P) (f k)

theorem Small.unique {w : Ω → ℝ} (hf : Small P f)
    (he : ∀ᵐ ω ∂P, ∀ k, w ω = f k ω) : ∀ᵐ ω ∂P, w ω = 0 := by
  have hi := (hf.1 0).congr (he.mono fun ω h => (h 0).symm)
  have hz : (∫ ω, |w ω| ∂P) = 0 := by
    apply tendsto_nhds_unique (tendsto_const_nhds (f:=atTop (α:=ℕ)))
    exact hf.2.congr (fun k => integral_congr_ae (he.mono fun ω h => congrArg abs (h k).symm))
  exact (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hi.abs).mp hz
    |>.mono fun _ h => abs_eq_zero.mp h

variable [IsProbabilityMeasure P]

def sumErr (M : Mesh s t) (X q z : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :=
  M.total (fun r u => z r ω * err X q r u ω) k

theorem small_err (M : Mesh s t) (h : Bounded X q F P C)
    {z : ℝ≥0 → Ω → ℝ} (ha : Adapted F z) (hb : ∀ᵐ ω ∂P, ∀ r, |z r ω| ≤ D) :
    Small P (sumErr M X q z) := by
  obtain ⟨hi,hl⟩ := weighted_error M h z ha (fun r => hb.mono fun ω H => H r)
  exact ⟨fun k => (hi k).integrable (by norm_num),hl⟩

#print axioms Small.unique
#print axioms small_err
end DotBias6.LogGrid
