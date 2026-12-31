import Unified.Laplace30.RelativeHeat

/-! Disjoint atomic approximations of two finite measures. The two
images are on alternating half-cells, and masses are kept exactly. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
set_option maxHeartbeats 1600000
variable {α γ L b : ℝ} {T : ℝ≥0} {r : Regularization α}
    {P : Terminal} {f : ℝ → ℝ}


def rounding (n : ℕ) (a x : ℝ) := ((⌊((n:ℝ)+1)*x⌋ : ℤ) + a) / ((n:ℝ)+1)

theorem rounding_meas (n : ℕ) (a : ℝ) : Measurable (rounding n a) := by
  unfold rounding
  fun_prop

theorem rounding_tendsto {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (x : ℝ) :
    Tendsto (fun n => rounding n a x) atTop (𝓝 x) := by
  have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have lo := (tendsto_const_nhds (x := x) (f := (atTop : Filter ℕ))).sub hz
  have hi := (tendsto_const_nhds (x := x) (f := (atTop : Filter ℕ))).add hz
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
  · intro n
    have hp : 0 < (n:ℝ) + 1 := by positivity
    change x - 1/((n:ℝ)+1) ≤ rounding n a x
    unfold rounding
    rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith [ha.1,Int.lt_floor_add_one (((n:ℝ)+1)*x)]
  · intro n
    have hp : 0 < (n:ℝ) + 1 := by positivity
    change rounding n a x ≤ x + 1/((n:ℝ)+1)
    unfold rounding
    rw [div_le_iff₀ hp,add_mul x (1/((n:ℝ)+1)),div_mul_cancel₀ _ hp.ne']
    linarith [ha.2,Int.floor_le (((n:ℝ)+1)*x)]

theorem rounding_disjoint (n : ℕ) (K : Set ℝ) :
    Disjoint (rounding n 0 '' K) (rounding n (1/2) '' K) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,_,rfl⟩ ⟨y,_,h⟩
  unfold rounding at h
  have hp : 0 < (n:ℝ) + 1 := by positivity
  have he := (div_left_inj₀ hp.ne').mp h
  rw [add_zero] at he
  have ha := congrArg Int.floor he
  have half : ⌊(1:ℝ)/2⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  rw [Int.floor_intCast_add,half,add_zero,Int.floor_intCast] at ha
  rw [ha] at he
  linarith

theorem rounding_finite (n : ℕ) (a : ℝ) {K : Set ℝ} (hk : IsCompact K) :
    (rounding n a '' K).Finite := by
  obtain ⟨u,hu⟩ := hk.bddBelow
  obtain ⟨v,hv⟩ := hk.bddAbove
  let t := (n:ℝ)+1
  have hp : 0 ≤ t := by unfold t; positivity
  refine ((Set.finite_Icc ⌊t*u⌋ ⌊t*v⌋).image (fun i : ℤ => ((i:ℝ)+a)/t)).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨⌊t*x⌋,⟨Int.floor_mono (mul_le_mul_of_nonneg_left (hu hx) hp),
    Int.floor_mono (mul_le_mul_of_nonneg_left (hv hx) hp)⟩,rfl⟩

theorem mass_rounding (n : ℕ) (a : ℝ) (μ : State) :
    mass (μ.map (rounding n a)) = mass μ := by
  rw [mass,Measure.real,FiniteMeasure.toMeasure_map,Measure.map_apply (rounding_meas ..)
    MeasurableSet.univ,preimage_univ]
  rfl

theorem supported_rounding (n : ℕ) (a : ℝ) {K : Set ℝ} (hk : IsCompact K)
    {μ : State} (hμ : μ Kᶜ = 0) :
    (μ.map (rounding n a)) (rounding n a '' K)ᶜ = 0 := by
  rw [FiniteMeasure.map_apply μ (rounding_meas ..)
    (rounding_finite n a hk).measurableSet.compl]
  have hsub : rounding n a ⁻¹' (rounding n a '' K)ᶜ ⊆ Kᶜ :=
    fun x hx hy => hx ⟨x,hy,rfl⟩
  apply le_antisymm _ (bot_le (a := _))
  apply le_trans _ hμ.le
  rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact measure_mono hsub

theorem weak_rounding {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (μ : State) :
    Tendsto (fun n => μ.map (rounding n a)) atTop (𝓝 μ) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have h := tendsto_integral_of_dominated_convergence (μ := μ.toMeasure)
    (F := fun n x => g (rounding n a x)) (f := g) (fun _ => ‖g‖)
    (fun n => (g.continuous.measurable.comp (rounding_meas n a)).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun _ => g.norm_coe_le_norm _)
    (ae_of_all _ fun x => (g.continuous.tendsto x).comp (rounding_tendsto ha x))
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [FiniteMeasure.toMeasure_map,integral_map (rounding_meas n a).aemeasurable
    g.continuous.measurable.aestronglyMeasurable]

end Unified.Laplace30
