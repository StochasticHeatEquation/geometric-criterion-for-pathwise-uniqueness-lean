import Unified.DotTakeover.L40.OriginalDefect

/-! Space-time telescoping and the original integral, with physical conditional
expectation at s - 400 h. The whole interval of scales in the spectral
assertion is used for the window bounds, including h = l. -/
noncomputable section
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry.L40
open SHEClosed.Joint (scaling)
open Unified.Theory14
open Unified.JointTransport.Rigidity (Spectral)
set_option maxHeartbeats 1200000
universe w z
local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {K : Local17.Physical.Law} {α γ ρ k : ℝ} {Φ : FM → ℝ}
    {μ : FM} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {a b h l r t : ℝ}

/-- The spectral bound on Q_b V supplies both of the windows which were
assumptions of weak_zoom_defect_decay. The lower endpoint controls all l. -/
theorem windowsOfV (sx : BoundarySolution P F K α γ μ X u)
    (hm : μ ≠ 0) (hp : 0 < ρ) {C : ℝ} (hc : 0 ≤ C)
    (price : ∀ b ∈ Ioc (0:ℝ) 1, ∀ ν,
      unitQ K (scaling α γ) b (wide 128) ν ≤ C * b^ρ * wide 128 ν) :
    ZoomWindows P X (scaling α γ) ρ := by
  have law : Local17.Physical.actualLaw.{w} K α γ := by
    rcases sx with ⟨W,s,rfl,rfl⟩ | ⟨d,N,s,rfl,rfl⟩
    · exact Local17.Physical.white_actual_law s.admissible
    · exact Local17.Physical.jump_actual_law (a := d) s.admissible
  have hk : 1/2 ≤ scaling α γ := Local17.Physical.power_half law
  let k := scaling α γ
  have mV : Measurable (wide 128) := weightMeas (by norm_num : (0:ℝ)<128) (1/4)
  intro a b ha _
  obtain ⟨data,z,_⟩ := sx.data hm ha
  refine ⟨C * a^(-ρ) * capAt μ k a,?_⟩
  intro l hl h hh hle x
  have lp := ha.trans_le hl.1
  refine ⟨weightObservation data.1.adapted data.1.initial data.2.2.2
    (by norm_num : (0:ℝ)<128) (show (1/4:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)
    hh k l x,?_⟩
  rw [boundary_zoom_read (k := scaling α γ) data z mV hh hle x]
  refine (price _ ⟨div_pos hh lp,(div_le_one lp).mpr hle⟩ _).trans ?_
  have hm0 : 0 ≤ capAt μ k a := by
    unfold capAt
    exact add_nonneg zero_le_one (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg ha.le _) measureReal_nonneg) (heatKernel_nonneg _ _))
  calc
    _ ≤ C * (h/l)^ρ * capAt μ k a := mul_le_mul_of_nonneg_left
      (initialZoomBound ha hl.1 hk x) (by positivity)
    _ = C * l^(-ρ) * capAt μ k a * h^ρ := by
      rw [Real.div_rpow hh.le lp.le,Real.rpow_neg lp.le,div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hl.1
        (neg_nonpos.mpr hp.le)) hc) hm0) (Real.rpow_nonneg hh.le _)

/-- Original weak-zoom entry with the two window assumptions discharged. -/
theorem weakZoomOfSpectral (pair : SharedZoomDriver P F K α γ μ X Y u v)
    (hm : μ ≠ 0) (q : Spectral K (scaling α γ) ρ Φ)
    {C : ℝ} (hc : 0 ≤ C)
    (price : ∀ b ∈ Ioc (0:ℝ) 1, ∀ ν,
      unitQ K (scaling α γ) b (wide 128) ν ≤ C * b^ρ * wide 128 ν) :
    ZoomDefectDecay P F Φ X Y (scaling α γ) ρ := by
  obtain ⟨sx,sy⟩ := pair.marginals
  exact weak_zoom_defect_decay pair hm q.rho.1 q.rho.2 q.meas q.weight
    (fun b hb hu => q.eigen b ⟨hb,hu⟩)
    (windowsOfV sx hm q.rho.1 hc price) (windowsOfV sy hm q.rho.1 hc price)

/-- Literal order of the factors in the V8 statement. -/
def scaledIntegral (P : Measure Ω) (F : Filtration ℝ≥0 m) (Φ : FM → ℝ)
    (X Y : Paths.Process Ω) (k ρ a b : ℝ) (n : ℕ) : ℝ :=
  ∫ s in Icc a b, ∫ x, weight x * scale n^(-ρ) *
      (∫ w, localDefect P F Φ X Y k ρ (scale n) s x w ∂P)

omit [F.IsRightContinuous] [F.IsComplete P] in
/-- After the cutoff the alternating boundary terms cancel on [a,b+2].
In particular the *series* of the original, unshifted scaled losses converges. -/
theorem defectSeriesOfLocal (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (loc : NonnegativeDefect P F Φ X Y k ρ) (ha : 0 < a) (hab : a < b) :
    Summable (scaledIntegral P F Φ X Y k ρ a b) := by
  obtain ⟨N,ib,pos,mono,tel⟩ := localAreaSequence px py mx my mf dom loc ha b
  let D := fun n s => ∫ x, weight x * stepLoss P F Φ X Y k ρ n s x
  obtain ⟨M,_,pM,bound⟩ := defectTransport (D := D) (ρ := ρ) hab.le ib pos mono tel
  obtain ⟨j,hj⟩ := eventually_atTop.1 bound
  let f := scaledIntegral P F Φ X Y k ρ a b
  let H := fun n => M (n+j)
  have step (n : ℕ) : 0 ≤ f (n+j) ∧
      f (n+j) ≤ (402:ℝ)^ρ * (H n - H (n+1)) := by
    unfold f scaledIntegral H
    rw [orderFactors,show n+1+j=n+j+1 by omega]
    exact hj _ (by omega)
  apply (summable_nat_add_iff j).mp
  refine summable_of_sum_le (c := (402:ℝ)^ρ * H 0) (fun i => (step i).1) ?_
  intro S
  let r := S.sup id + 1
  have sub : S ⊆ Finset.range r := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  calc
    _ ≤ ∑ i ∈ Finset.range r, f (i+j) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (step i).1)
    _ ≤ ∑ i ∈ Finset.range r, (402:ℝ)^ρ * (H i - H (i+1)) :=
      Finset.sum_le_sum fun i _ => (step i).2
    _ = (402:ℝ)^ρ * (H 0 - H r) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (pM _)) (by positivity)

theorem defectSeries (pair : SharedZoomDriver P F K α γ μ X Y u v)
    (hm : μ ≠ 0) (q : Spectral K (scaling α γ) ρ Φ) (ha : 0 < a) (hab : a < b) :
    Summable (scaledIntegral P F Φ X Y (scaling α γ) ρ a b) := by
  have sign := (defectFromSpectral pair hm q).1
  obtain ⟨sx,sy⟩ := pair.marginals
  have px := (sx.data hm ha).1.1
  have py := (sy.data hm ha).1.1
  refine defectSeriesOfLocal px py ?_ ?_ q.meas q.weight sign ha hab
  · rcases sx with ⟨W,s,_⟩ | ⟨d,N,s,_⟩
    · exact (gaussianMassVariation s).1
    · exact (stableMassVariation s).1
  · rcases sy with ⟨W,s,_⟩ | ⟨d,N,s,_⟩
    · exact (gaussianMassVariation s).1
    · exact (stableMassVariation s).1

/-- The actual time cutoff and the limit with no separate estimate on the
positive error, no assumption of convergence, and no criticality condition. -/
theorem defect_decay_proof (pair : SharedZoomDriver P F K α γ μ X Y u v)
    (hm : μ ≠ 0) (q : Spectral K (scaling α γ) ρ Φ)
    (τ T : ℝ) (hτ : 0 < τ) (hT : τ < T) :
    (∀ᶠ n in atTop, 400 * scale n < τ) ∧
    Tendsto (fun n => ∫ s in Icc τ T, ∫ x, Real.exp (-Real.sqrt (1+x^2)) * scale n^(-ρ) *
      (∫ w, localDefect P F Φ X Y (scaling α γ) ρ (scale n) s x w ∂P)) atTop (𝓝 0) := by
  refine ⟨?_,(defectSeries pair hm q hτ hT).tendsto_atTop_zero⟩
  filter_upwards [scalesSmall hτ] with n hn
  linarith [scalePos n]

end CriticalGeometry.L40

