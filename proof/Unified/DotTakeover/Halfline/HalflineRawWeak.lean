import Unified.DotTakeover.Halfline.HalflineRawCadlag
open Filter Set MeasureTheory Unified Unified.Mild SheTheorem SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Takeover.Unsmoothed
open Stable Limit Driven Slice PathSpace
attribute [local instance] measure_borel measure_countable
variable {ν η : Measure Point} [SFinite ν] [SFinite η] {w : Point → ℝ} {μ : FiniteMeasure ℝ} {t : ℝ≥0}

theorem raw_initial_mass (μ : FiniteMeasure ℝ) {t : ℝ} (ht : 0 < t) (f : ℝ →ᵇ ℝ) :
    accumulated (rawInitial μ) f t = ∫ y, f y ∂μ := by
  unfold accumulated
  apply integral_congr_ae
  filter_upwards with y
  simp [rawInitial,ht.le]

theorem raw_combine_eq (ht : 0 < t) (hw : Measurable w)
    (hi : Integrable (activeValue w 1 t) ν) (hj : Integrable (activeValue w 1 t) η)
    {p : ℝ → ℝ → ℝ}
    (he : ∀ᵐ r ∂volume.restrict (Ioc 0 (t:ℝ)), p r =ᵐ[volume]
      superpose (rawInitial μ) (source hw hi) (source hw hj) r)
    {f g : ℝ →ᵇ ℝ} (h : Probe f g) :
    IntegrableOn (fun r : ℝ => ∫ x, p r x * g x) (Ioc 0 (t:ℝ)) ∧
    combine (rawInitial μ) (source hw hi) (source hw hj) f t =
      (∫ x, f x ∂μ) +
      1/2 * (∫ s in Ioc 0 (t:ℝ), ∫ x, p s x * g x) +
      (finiteAt ν w f t - finiteAt η w f t) := by
  let I := rawInitial μ
  let N := source hw hi
  let B := source hw hj
  have ht' : (t:ℝ) ∈ Ioc 0 (t:ℝ) := ⟨NNReal.coe_pos.mpr ht,le_rfl⟩
  have hproj : (fun r : ℝ => ∫ x, p r x * g x) =ᵐ[volume.restrict (Ioc 0 (t:ℝ))]
      (fun r => combine I N B g r) := combine_projection I N B g he
  have hI := response_int I g (t:ℝ)
  have hN := response_int N g (t:ℝ)
  have hB := response_int B g (t:ℝ)
  refine ⟨((hI.add hN).sub hB).congr hproj.symm,?_⟩
  rw [integral_congr_ae hproj]
  unfold combine
  rw [probe_step I h,probe_step N h,probe_step B h,raw_initial_mass _ ht'.1,
    source_mass _ _ ht',source_mass _ _ ht']
  have hs := integral_sub (hI.add hN) hB
  simp only [Pi.add_apply] at hs
  rw [hs,MeasureTheory.integral_add hI hN]
  ring

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] {δ : Index} {k : ℕ} (D : MarkedPRM δ P F) (L : Layer δ k)
  (μ : FiniteMeasure ℝ) {a γ : ℝ} (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "v" => rawStage D L μ b hk hg
local notation "X" => rawPath D L μ b hk hg
variable [F.IsComplete P]
theorem raw_weak_density :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ∀ f g : ℝ →ᵇ ℝ, Probe f g →
      IntegrableOn (fun r : ℝ => ∫ x, (v r.toNNReal ω x:ℝ)*g x) (Ioc 0 (t:ℝ)) ∧
      (∫ x, f x ∂X t ω) = (∫ x, f x ∂μ) +
        1/2 * (∫ r in Ioc (0:ℝ) (t:ℝ), ∫ x, (v r.toNNReal ω x:ℝ)*g x) +
        pre D L b γ v (block 0 t f) ω := by
  have hv := raw_pred D L μ b hk hg
  obtain ⟨hη,hi⟩ := finite_on_boxes b hg.1 hg.2 hv (boxes D L).1 (boxes D L).2 1
  filter_upwards [hi,(boxes D L).1,sparse_history D L] with ω hw hν hs t ht
  obtain ⟨hN,hj⟩ := hw
  have hm := eval_field hv ω
  have hmark := mark_meas (u:=v) b γ k ω hm
  have hp (z) : 0 ≤ marked b γ k v ω z :=
    mul_nonneg ENNReal.toReal_nonneg (le_max_right ..)
  let I := rawInitial μ
  let N := source hmark (hj t).1
  let B := source hmark (hj t).2
  have hx : (fun x => (v t ω x:ℝ)) =ᵐ[volume] superpose I N B t := by
    filter_upwards with x
    rw [superpose,rawInitial_heat,source_heat _ _ le_rfl,source_heat _ _ le_rfl]
    exact pointwise_raw D L μ b hk hg hν (hs t) ht x
  have hr : ∀ᵐ r ∂volume.restrict (Ioc 0 (t:ℝ)),
      (fun x => (v r.toNNReal ω x : ℝ)) =ᵐ[volume] superpose I N B r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr'
    have hrt : r.toNNReal ≤ t := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hr'.1.le];exact hr'.2)
    have hpos : 0 < r.toNNReal := Real.toNNReal_pos.mpr hr'.1
    filter_upwards with x
    rw [superpose,rawInitial_heat,source_heat _ _ hr'.2,source_heat _ _ hr'.2]
    have e := pointwise_raw D L μ b hk hg hν (hs r.toNNReal) hpos x
    simpa only [Real.coe_toNNReal _ hr'.1.le,Driven.observed] using e
  obtain ⟨he',hy⟩ := raw_combine ht (field_at hm t) hmark hp
    (hj t).1 (hj t).2 (no_rate_atom L t) hx
  intro f g h
  obtain ⟨hInt,hEq⟩ := raw_combine_eq (μ:=μ) ht hmark (hj t).1 (hj t).2 hr h
  refine ⟨hInt,?_⟩
  rw [show X t ω = post (v t ω) (Driven.observed D L ω) (marked b γ k v ω) t from ite_eq_right ht.ne']
  calc
    _ = response I f t + (finiteRead _ _ (endTest true t f) - finiteRead _ _ (endTest true t f)) := hy f
    _ = combine I N B f t := by
      unfold combine I N B
      rw [source_response,source_response]
      ring
    _ = _ := by
      rw [hEq]
      simp only [finiteAt,Real.toNNReal_coe]
      rfl

#print axioms raw_combine_eq
#print axioms raw_weak_density
end SHEClosed.Actual.Takeover.Unsmoothed
