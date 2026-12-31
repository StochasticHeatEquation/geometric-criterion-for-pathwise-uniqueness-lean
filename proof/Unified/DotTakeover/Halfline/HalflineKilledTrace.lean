import Unified.DotTakeover.Halfline.HalflineKilledPulsePair
open Filter Set MeasureTheory Unified Unified.Mild SheTheorem SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven Unsmoothed SHEClosed.Actual.Limit SHEClosed.Actual.Slice
attribute [local instance] measure_borel measure_countable
variable {H : Set ℝ} {d : ℝ}
def densityFinite (u : ℝ → ℝ≥0) : FiniteMeasure ℝ := by
  classical
  exact if h : IsFiniteMeasure (Paths.densityMeasure u) then ⟨Paths.densityMeasure u,h⟩ else 0
theorem densityFinite_coe {u : ℝ → ℝ≥0} (hi : Integrable fun x => (u x : ℝ)) :
    (densityFinite u).toMeasure = Paths.densityMeasure u := by
  unfold densityFinite
  erw [dite_eq_left (density_finite hi)]
  rfl

theorem densityFinite_pair {u : ℝ → ℝ≥0} (hi : Integrable fun x => (u x : ℝ)) (hm : Measurable u)
    (f : ℝ →ᵇ ℝ) : (∫ x, f x ∂densityFinite u) = ∫ x, (u x : ℝ)*f x := by
  rw [densityFinite_coe hi,Paths.densityMeasure,integral_withDensity_eq_integral_smul hm]
  rfl
def killedSpread (H : Set ℝ) (d : ℝ) (β : FiniteMeasure ℝ) (t : ℝ) :=
  densityFinite (fun x => (seedK H d β (t,x)).toNNReal)

theorem seed_nonneg (side : H = Ioi d ∨ H = Iio d) (β : FiniteMeasure ℝ) (t x : ℝ) :
    0 ≤ seedK H d β (t,x) := integral_nonneg fun y => (killed_all_bounds side t x y).1

theorem killedSpread_coe (side : H = Ioi d ∨ H = Iio d) (β : FiniteMeasure ℝ) (t : ℝ) :
    (killedSpread H d β t).toMeasure = Paths.densityMeasure (fun x => (seedK H d β (t,x)).toNNReal) := by
  apply densityFinite_coe
  refine (killed_density_int side (rawInitial β) t).congr (ae_of_all _ fun x => ?_)
  rw [killed_raw_initial]
  exact (Real.coe_toNNReal _ (seed_nonneg side β t x)).symm

theorem killedSpread_pair (side : H = Ioi d ∨ H = Iio d) (β : FiniteMeasure ℝ) (t : ℝ) (f : ℝ →ᵇ ℝ) :
    (∫ x, f x ∂killedSpread H d β t) = ∫ x, seedK H d β (t,x)*f x := by
  have hm : Measurable (fun x => seedK H d β (t,x)) :=
    (seed_slices side β t 0).meas.comp (measurable_const.prodMk measurable_id)
  have hnn : Measurable (fun x => (seedK H d β (t,x)).toNNReal) := measurable_real_toNNReal.comp hm
  rw [killedSpread_coe side,Paths.densityMeasure,integral_withDensity_eq_integral_smul hnn]
  simp only [NNReal.smul_def,Real.coe_toNNReal _ (seed_nonneg side β _ _),smul_eq_mul]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] {α : Index} {k : ℕ} (D : MarkedPRM α P F) (L : Layer α k)
  (β : FiniteMeasure ℝ) {γ : ℝ} (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "b" => SHEClosed.Conditional.Scheme.power (α:=α.val)
local notation "v" => killedStage (H:=H) (d:=d) D L β hk hg
def killedMeasure (t : ℝ≥0) (ω : Ω) : FiniteMeasure ℝ := densityFinite (v t ω)
local notation "Y" => killedMeasure (H:=H) (d:=d) D L β hk hg
variable [F.IsComplete P]
theorem killed_trace (side : H = Ioi d ∨ H = Iio d) {σ : FiniteMeasure ℝ}
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (hle : β.toMeasure ≤ σ.toMeasure) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      (Y t ω).toMeasure = Paths.densityMeasure (v t ω) ∧
      ∀ f : ℝ →ᵇ ℝ, (∫ x, f x ∂Y t ω) = (∫ x, seedK H d β (t,x)*f x) +
        pre D L b γ v (endKilledTest H d t f) ω := by
  have hv := killed_stage_pred (d:=d) D L β hk hg (open_side side).measurableSet
  obtain ⟨hη,hi⟩ := finite_on_boxes b hg.1 hg.2 hv (boxes D L).1 (boxes D L).2 1
  filter_upwards [hi,(boxes D L).1,sparse_history D L] with ω hw hν hs t ht
  obtain ⟨hN,hj⟩ := hw
  have hm := eval_field hv ω
  have hmark := mark_meas (u:=v) b γ k ω hm
  let I := rawInitial β
  let N := source hmark (hj t).1
  let B := source hmark (hj t).2
  have hx : (fun x => (v t ω x:ℝ)) =ᵐ[volume]
      fun x => densityKilled H d I t x + densityKilled H d N t x - densityKilled H d B t x := by
    filter_upwards with x
    rw [killed_raw_initial,killed_source_heat _ _ le_rfl,killed_source_heat _ _ le_rfl]
    exact pointwise_killed D L β hk hg side hb hle hν (hs t) ht x
  have hu : Integrable (fun x => (v t ω x:ℝ)) :=
    (((killed_density_int side I t).add (killed_density_int side N t)).sub
      (killed_density_int side B t)).congr hx.symm
  refine ⟨densityFinite_coe hu,fun f => ?_⟩
  change (∫ x, f x ∂densityFinite (v t ω)) = _
  rw [densityFinite_pair hu (field_at hm t)]
  have hI := (killed_density_int side I t).mul_bdd f.continuous.aestronglyMeasurable
    (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have hN := (killed_density_int side N t).mul_bdd f.continuous.aestronglyMeasurable
    (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have hB := (killed_density_int side B t).mul_bdd f.continuous.aestronglyMeasurable
    (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  calc
    _ = ∫ x, (densityKilled H d I t x * f x + densityKilled H d N t x * f x) -
      densityKilled H d B t x * f x := by
      apply integral_congr_ae
      filter_upwards [hx] with x hx'
      rw [hx',sub_mul,add_mul]
    _ = (∫ x, densityKilled H d I t x * f x) +
      (∫ x, densityKilled H d N t x * f x) - (∫ x, densityKilled H d B t x * f x) := by
      have h := integral_sub (hI.add hN) hB
      simp only [Pi.add_apply] at h
      rw [h,integral_add hI hN]
    _ = _ := by
      simp only [I,N,B,killed_raw_initial,killed_source_heat _ _ le_rfl]
      rw [killed_source_pair side hmark (hj t).1 f,killed_source_pair side hmark (hj t).2 f]
      change _ = (∫ x, seedK H d β (t,x)*f x) + (finiteRead _ _ _ - finiteRead _ _ _)
      ring

#print axioms killedSpread_coe
#print axioms killedSpread_pair
#print axioms killed_trace
end SHEClosed.Actual.Takeover.Halfline
