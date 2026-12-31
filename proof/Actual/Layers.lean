import Actual.JumpRisk
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open Stable
variable {ι : Stable.Index} {k : ℕ}

/-- Retain a deterministic mark set and relabel its marks. -/
structure Layer (ι : Stable.Index) (k : ℕ) where
  S : Set ℝ
  measurable : MeasurableSet S
  finite : marks ι S ≠ ∞
  tag : ℝ → ℝ
  borel : Measurable tag
  limits : ∀ z ∈ S, 0 ≤ tag z ∧ tag z ≤ k

def weight (L : Layer ι k) := L.S.indicator L.tag

theorem weight_meas (L : Layer ι k) : Measurable (weight L) := L.borel.indicator L.measurable

theorem weight_bound (L : Layer ι k) (z : ℝ) : ‖weight L z‖ ≤ k := by
  by_cases hz : z ∈ L.S
  · rw [weight,indicator_of_mem hz,Real.norm_of_nonneg (L.limits _ hz).1]
    exact (L.limits _ hz).2
  · simp [weight,hz]

def markSet (L : Layer ι k) : Set Point := univ ×ˢ univ ×ˢ L.S
def relabel (L : Layer ι k) : Point → Point := Prod.map id (Prod.map id L.tag)
def select (L : Layer ι k) (ν : Measure Point) := (ν.restrict (markSet L)).map (relabel L)

theorem markSet_meas (L : Layer ι k) : MeasurableSet (markSet L) :=
  MeasurableSet.univ.prod (MeasurableSet.univ.prod L.measurable)

theorem relabel_meas (L : Layer ι k) : Measurable (relabel L) :=
  measurable_id.prodMap (measurable_id.prodMap L.borel)

theorem projected (L : Layer ι k) :
    select L (intensity ι) = ((volume : Measure ℝ).comap NNReal.toReal).prod
      (volume.prod (((Stable.marks ι).restrict L.S).map L.tag)) := by
  let : SigmaFinite ((volume : Measure ℝ).comap NNReal.toReal) :=
    SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have hh (μ : Measure ℝ) [SFinite μ] (f : ℝ → ℝ) (hf : Measurable f) :
      (volume : Measure ℝ).prod (μ.map f) = ((volume : Measure ℝ).prod μ).map (Prod.map id f) :=
    by simpa using (Measure.map_prod_map (volume : Measure ℝ) μ measurable_id hf)
  have ht := Measure.map_prod_map ((volume : Measure ℝ).comap NNReal.toReal)
    ((volume : Measure ℝ).prod ((Stable.marks ι).restrict L.S)) measurable_id
    (measurable_id.prodMap L.borel)
  rw [select,markSet,intensity,← Measure.prod_restrict,Measure.restrict_univ,
    ← Measure.prod_restrict,Measure.restrict_univ,hh _ _ L.borel,relabel]
  exact (by simpa using ht.symm)

def truncated (ι : Stable.Index) (hk : 0 < k) : Layer ι k where
  S := Icc (1/(k:ℝ)) (k:ℝ)
  measurable := measurableSet_Icc
  finite := by
    have hp : 0 < 1/(k:ℝ) := by positivity
    apply ne_top_of_le_ne_top _ (measure_mono (show Icc (1/(k:ℝ)) (k:ℝ) ⊆ Ioi ((1/(k:ℝ))/2)
      from fun _ he => lt_of_lt_of_le (half_lt_self hp) he.1))
    rw [marks_above _ (half_pos hp)]
    exact ENNReal.ofReal_ne_top
  tag := id
  borel := measurable_id
  limits := fun _ hz => ⟨le_trans (by positivity) hz.1,hz.2⟩

theorem truncated_scale (ι : Stable.Index) (hk : 0 < k) :
    ScaleBound ι (weight (truncated ι hk)) ι.val (BridgeScale.C ι) := by
  intro x
  rw [← BridgeScale.cost_scale]
  apply lintegral_mono
  intro z
  dsimp only
  by_cases hz : z ∈ (truncated ι hk).S
  · rw [weight,indicator_of_mem hz,max_eq_left (show 0 ≤ z from ((truncated ι hk).limits z hz).1)]
    exact le_rfl
  · simp [weight,hz]

def threshold (ι : Stable.Index) (k : ℕ) :=
  (Stable.coefficient ι / (ι.val * (2 * (k:ℝ)^2))) ^ (ι.val⁻¹)

theorem threshold_mass (ι : Stable.Index) (hk : 0 < k) :
    Stable.marks ι (Ioi (threshold ι k)) = ENNReal.ofReal (2*(k:ℝ)^2) := by
  have ha := zero_lt_one.trans ι.property.1
  have hc := coefficient_pos ι
  have hx : 0 < Stable.coefficient ι / (ι.val * (2 * (k:ℝ)^2)) := by positivity
  rw [threshold,marks_above _ (Real.rpow_pos_of_pos hx _),Real.rpow_inv_rpow hx.le ha.ne']
  congr 1
  field_simp

/-- Gaussian prelimit. A finite tail of an auxiliary PRM supplies exactly
2k² atoms per unit area. Their observed marks all equal 1/k. -/
def atomic (ι : Stable.Index) (hk : 0 < k) : Layer ι k where
  S := Ioi (threshold ι k)
  measurable := measurableSet_Ioi
  finite := by rw [threshold_mass ι hk];exact ENNReal.ofReal_ne_top
  tag := fun _ => 1/(k:ℝ)
  borel := measurable_const
  limits := fun _ _ => by
    have hl : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    exact ⟨by positivity,(div_le_self zero_le_one hl).trans hl⟩

theorem atomic_intensity (ι : Stable.Index) (hk : 0 < k) :
    select (atomic ι hk) (intensity ι) = ((volume : Measure ℝ).comap NNReal.toReal).prod
      (volume.prod (ENNReal.ofReal (2*(k:ℝ)^2) • Measure.dirac (1/(k:ℝ)))) := by
  rw [projected]
  simp only [atomic,Measure.map_const,Measure.restrict_apply_univ,threshold_mass ι hk]

theorem truncated_intensity (ι : Stable.Index) (hk : 0 < k) :
    select (truncated ι hk) (intensity ι) =
      (intensity ι).restrict (univ ×ˢ univ ×ˢ Icc (1/(k:ℝ)) (k:ℝ)) := by
  exact Measure.map_id

theorem atomic_scale (ι : Stable.Index) (hk : 0 < k) :
    ScaleBound ι (weight (atomic ι hk)) 2 2 := by
  intro x
  let S := Ioi (threshold ι k)
  have he : (fun z => cost (x * weight (atomic ι hk) z)) =
      S.indicator (fun _ => cost (x * (1/(k:ℝ)))) := by
    ext z
    by_cases hz : z ∈ S <;> simp [weight,atomic,show S = Ioi (threshold ι k) from rfl] at hz ⊢ <;>
      simp [hz]
  rw [he,lintegral_indicator measurableSet_Ioi,setLIntegral_const,
    threshold_mass ι hk,ENNReal.rpow_two]
  refine (mul_le_mul' (min_le_left ..) le_rfl).trans (le_of_eq ?_)
  rw [eNorm_mul,mul_pow,← ofReal_norm (1/(k:ℝ)),Real.norm_of_nonneg (by positivity : 0 ≤ 1/(k:ℝ)),
    mul_assoc,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    show (1/(k:ℝ))^2 * (2*(k:ℝ)^2) = 2 by field_simp]
  norm_num [mul_comm]
end SHEClosed.Actual.Limit
