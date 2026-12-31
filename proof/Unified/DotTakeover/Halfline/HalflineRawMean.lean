import Unified.DotTakeover.Halfline.HalflineRawStage
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Takeover.Unsmoothed
open SheTheorem Stable Limit Slice PathSpace Driven
attribute [local instance] measure_borel measure_countable
def rawInitial (μ : FiniteMeasure ℝ) : Pulse μ.toMeasure where
  s := fun _ => 0
  y := id
  w := fun _ => 1
  time := measurable_const
  site := measurable_id
  weight := measurable_const
  finite := integrable_const 1

theorem rawInitial_heat (μ : FiniteMeasure ℝ) (t x : ℝ) :
    Limit.density (rawInitial μ) t x = HeatStart.evolve μ t x := by
  unfold Limit.density HeatStart.evolve
  apply integral_congr_ae
  filter_upwards with y
  simp only [emission,rawInitial,id_eq,NNReal.coe_zero,sub_zero,mul_one]
  rw [← neg_sub x y,heatKernel_neg]

theorem rawInitial_test (μ : FiniteMeasure ℝ) {t : ℝ≥0} (ht : 0 < t) (f : ℝ →ᵇ ℝ) :
    response (rawInitial μ) f t = ∫ x, HeatStart.evolve μ t x * f x := by
  rw [← no_diagonal (rawInitial μ) f (ae_of_all _ fun _ => ht.ne)]
  simp_rw [rawInitial_heat]

variable {ν η : Measure Point} [SFinite ν] [SFinite η] {w : Point → ℝ} {u : ℝ → ℝ≥0}
  {t : ℝ≥0} {μ : FiniteMeasure ℝ}

theorem raw_combine (ht : 0 < t) (hm : Measurable u)
    (hw : Measurable w) (hp : ∀ z, 0 ≤ w z)
    (hi : Integrable (activeValue w 1 t) ν) (hj : Integrable (activeValue w 1 t) η)
    (hη : ∀ᵐ z ∂η, z.1 ≠ t)
    (he : (fun x => (u x : ℝ)) =ᵐ[volume]
      superpose (rawInitial μ) (source hw hi) (source hw hj) t) :
    (post u ν w t).toMeasure = Paths.densityMeasure u + jumpMass ν w t ∧
    ∀ f : ℝ →ᵇ ℝ, (∫ x, f x ∂post u ν w t) =
      response (rawInitial μ) f t +
          (finiteRead ν w (endTest true t f) - finiteRead η w (endTest true t f)) := by
  let I := rawInitial μ
  let N := source hw hi
  let B := source hw hj
  have hu : Integrable fun x => (u x : ℝ) :=
    (((emission_int I t).integral_prod_left.add
      (emission_int N t).integral_prod_left).sub (emission_int B t).integral_prod_left).congr he.symm
  refine ⟨post_coe hw hi ht hu,fun f => ?_⟩
  have hd : (∫ x, (u x : ℝ) * f x) = (∫ x, Limit.density I t x * f x) +
      (∫ x, Limit.density N t x * f x) - (∫ x, Limit.density B t x * f x) := by
    have hs := integral_sub ((density_int I f t).add (density_int N f t)) (density_int B f t)
    simp only [Pi.add_apply] at hs
    rw [← MeasureTheory.integral_add (density_int I f t) (density_int N f t),← hs]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx,superpose,sub_mul,add_mul]
  rw [post_integral hw hi ht hu hm hp f,hd,no_diagonal I f (ae_of_all _ fun _ => ht.ne),
    no_diagonal B f hη]
  calc
    _ = response I f t + (response N f t - response B f t) := by
      have h := diagonal N f t
      change response I f t + _ - response B f t + (∫ z, instant N t z * f (N.y z) ∂ν) = _
      linarith
    _ = _ := by rw [show N = source hw hi from rfl, show B = source hw hj from rfl, source_response, source_response]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] {δ : Index} {k : ℕ} (D : MarkedPRM δ P F) (L : Layer δ k)
  (μ : FiniteMeasure ℝ) {a γ : ℝ} (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "v" => rawStage D L μ b hk hg
def rawPath : Paths.Process Ω := fun t ω =>
  if t = 0 then μ else post (v t ω) (Driven.observed D L ω) (marked b γ k v ω) t
local notation "X" => rawPath D L μ b hk hg
variable [F.IsComplete P]
theorem raw_trace :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      (X t ω).toMeasure = Paths.densityMeasure (v t ω) +
        jumpMass (Driven.observed D L ω) (marked b γ k v ω) t ∧
      ∀ f : ℝ →ᵇ ℝ, (∫ x, f x ∂X t ω) =
        (∫ x, HeatStart.evolve μ t x * f x) + pre D L b γ v (endTest true t f) ω := by
  have hv := raw_pred D L μ b hk hg
  obtain ⟨hη,hi⟩ := finite_on_boxes b hg.1 hg.2 hv (boxes D L).1 (boxes D L).2 1
  filter_upwards [hi,(boxes D L).1,sparse_history D L] with ω hw hν hs t ht
  obtain ⟨hN,hj⟩ := hw
  have hm := eval_field hv ω
  have hmark := mark_meas (u:=v) b γ k ω hm
  have hp (z) : 0 ≤ marked b γ k v ω z :=
    mul_nonneg ENNReal.toReal_nonneg (le_max_right ..)
  have hx : (fun x => (v t ω x:ℝ)) =ᵐ[volume]
      superpose (rawInitial μ) (source hmark (hj t).1) (source hmark (hj t).2) t := by
    filter_upwards with x
    rw [superpose,rawInitial_heat,source_heat _ _ le_rfl,source_heat _ _ le_rfl]
    exact pointwise_raw D L μ b hk hg hν (hs t) ht x
  obtain ⟨hM,hf⟩ := raw_combine ht (field_at hm t) hmark hp
    (hj t).1 (hj t).2 (no_rate_atom L t) hx
  rw [show X t ω = post (v t ω) (Driven.observed D L ω) (marked b γ k v ω) t from ite_eq_right ht.ne']
  refine ⟨hM,fun f => ?_⟩
  calc
    _ = response (rawInitial μ) f t + _ := hf f
    _ = _ := by rw [rawInitial_test μ ht]; rfl

theorem raw_expectation (h : Admissible a γ) {t : ℝ≥0} (ht : 0 < t) (f : ℝ →ᵇ ℝ) :
    Integrable (fun ω => ∫ x, f x ∂X t ω) P ∧
    (∫ ω, ∫ x, f x ∂X t ω ∂P) =
      ∫ x, f x ∂spread μ (NNReal.coe_pos.mpr ht) := by
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have hv := raw_pred D L μ b hk hg
  have he := (raw_trace D L μ b hk hg).mono fun _ hw => (hw t ht).2 f
  rw [pre_eq D L b γ (end_good true t f) (end_within hn f) hv] at he
  obtain ⟨hi,hz⟩ := simple_mean D
    (active_window L b h (end_good true t f) (end_within hn f) hv) n
  refine ⟨((integrable_const _).add hi).congr (EventuallyEq.symm he),?_⟩
  rw [integral_congr_ae (show _ =ᵐ[P] _ from he),MeasureTheory.integral_add
    (integrable_const _) hi,integral_const,probReal_univ,one_smul,hz,add_zero,spread_test]

#print axioms raw_trace
#print axioms raw_expectation
end SHEClosed.Actual.Takeover.Unsmoothed
