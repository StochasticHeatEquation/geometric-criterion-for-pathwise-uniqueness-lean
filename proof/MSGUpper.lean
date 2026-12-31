import MSGEvents
import Unified.DotTakeover.SampleUpperFixed
import Unified.ManyLog.Upper

/- The denominator and both space-time integrals in the actual L02
   conclusion. No equality of laws or of events is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples.SameEvent
open Local16 VisitPair
open Local17.Physical (powerIndex)
open DotTakeover.Occupation (piMass sampleTime)
open DotTakeover.SampleUpper (earlySet goodSet observation v0)
open ManyLog (Data Windows h exponentA)
open SHEG14.FirstHit (PaperGrid meshSize samplingUnit samplingTau_eq samplingDelta samplingEta samplingCount)
universe w
variable {α γ : ℝ}
variable (d : ManyLog.Data α γ) (W : ManyLog.Windows) (p : ManyLog.Pair.{w} α γ)
    (i l : ℕ) (t x : ℝ)

open DotTakeover.SampleUpper (paperReadSum readSum)
open Local16.Window05 (massPower)

theorem read_sum :
    DotTakeover.SampleUpper.bracket (paperReadSum p.Q p.X p.Y (grid d W i)
      α γ W.H W.c₀ W.C₀ W.C₁ W.R) = ∑ j ∈ Finset.range (W.J d i), W.sample d p i j := by
  change DotTakeover.SampleUpper.bracket (readSum p.Q p.X p.Y (meshSize i)
    (grid d W i).q (powerIndex α γ) d.b W.H W.c₀ W.C₀ W.C₁ W.R
    ((grid d W i).Δ (exponentA α γ)) ((grid d W i).J (exponentA α γ))) = _
  rw [mesh,unit,step,count]
  let f := fun (j : ℕ) (t x : ℝ) => ∫ ω, W.S d p i j t x ω ∂p.Q
  let g := fun (j : ℕ) (t : ℝ) => ∫ x in Icc (-2:ℝ) 2, f j t x
  let T := Icc (5/4:ℝ) (3/2)
  let A := Icc (-2:ℝ) 2
  let s := Finset.range (W.J d i)
  have hg (j : ℕ) (_ : j ∈ s) : Integrable (g j) (volume.restrict T) :=
    (W.sample_int d p i j).2
  change (∫ t in T, ∫ x in A, ∑ j ∈ s, ∫ ω, observation p.X p.Y (h i) (W.u i)
    (powerIndex α γ) d.b W.H W.c₀ W.C₀ W.C₁ W.R (W.Δ d i).toNNReal t x j ω ∂p.Q) =
    ∑ j ∈ s, ∫ t in T, g j t
  rw [← integral_finsetSum s hg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet T from measurableSet_Icc)] with t ht
  have hf (j : ℕ) (_ : j ∈ s) : Integrable (f j t) (volume.restrict A) :=
    (W.sample_int d p i j).1 t ht
  change _ = ∑ j ∈ s, ∫ x in A, f j t x
  rw [← integral_finsetSum s hf]
  apply integral_congr_ae
  filter_upwards with x
  exact Finset.sum_congr rfl fun j _ => integral_congr_ae (observation_eq d W p i j t x ht)

def upperValue (q : ℕ → ManyLog.Pair.{w} α γ) (i n : ℕ) :=
  let g := grid d W i
  DotTakeover.SampleUpper.bracket (paperReadSum (q n).Q (q n).X (q n).Y g α γ
    W.H W.c₀ W.C₀ W.C₁ W.R) / ((g.J (massPower α γ):ℝ)*(g.q:ℝ)^d.b)

theorem values (q : ℕ → ManyLog.Pair.{w} α γ) : upperValue d W q = W.values d q := by
  funext i n
  change DotTakeover.SampleUpper.bracket (paperReadSum (q n).Q (q n).X (q n).Y (grid d W i)
    α γ W.H W.c₀ W.C₀ W.C₁ W.R) /
    (((grid d W i).J (exponentA α γ):ℝ)*((grid d W i).q:ℝ)^d.b) = _
  rw [read_sum,count,unit,← inv_mul_eq_div]
  rfl

theorem of_upper (q : ℕ → ManyLog.Pair.{w} α γ)
    (hu : Tendsto (fun i => limsup (upperValue d W q i) atTop) atTop (𝓝 0)) :
    ManyLog.Upper (W.values d q) := by
  rw [values d W q] at hu
  exact ManyLog.upper_real d W q hu

end Unified.ManySamples.SameEvent
