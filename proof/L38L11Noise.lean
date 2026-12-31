import DotL11Split
import Unified.RenewWhiteOperator
import Unified.Local16.RegBoundsTrue

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open SHEClosed.Actual (amplitude)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.White
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization 2}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State} {f q : ℕ → Shape} {C : ℝ}


/-- The weak equation supplies the original coefficient on the original W. -/
theorem root (sol : SchemePath (.white W) r.scheme γ μ X a) :
    Gaussian.RootInput W 1 μ X (amplitude r.scheme γ a) := by
  have hw : SHEClosed.Actual.Tight.Series.WhitePath W r.scheme γ μ X a := sol
  exact Gaussian.root_input W ⟨hw.data,hw.equation⟩

/-- Cut the actual coefficient at the given physical stop, including the stop. -/
theorem clipped (sol : SchemePath (.white W) r.scheme γ μ X a) (T : ℝ≥0) (n : ℕ) :
    Shift.WhiteInput W 1 (RegularizedBounds.clip (cut a T n) (amplitude r.scheme γ a)) := by
  have h := root sol
  refine ⟨RegularizedBounds.clip_pred (cut_stop (scheme_data sol).predictable T n)
    h.predictable,zero_le_one,fun t => ?_⟩
  filter_upwards [h.clock t] with ω hw
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hw
  simp only [Clock.power,RegularizedBounds.clip]
  split
  · exact le_rfl
  · simp

def rev (T : ℝ≥0) (δ : ℝ) (p : Shape) : Mild.Family :=
  fun t => p ((T:ℝ)+δ-t)

def test (T : ℝ≥0) (δ : ℝ) (p : Shape) : Mild.Test := Mild.onTime T (rev T δ p)

theorem test_meas {p : Shape} (hp : Measurable (Function.uncurry p)) :
    Measurable (test T δ p) := by
  let A : Set (ℝ≥0 × ℝ) := Prod.fst ⁻¹' Ioc (0:ℝ≥0) T
  have h : test T δ p = A.indicator (fun z => p ((T:ℝ)+δ-z.1) z.2) := by
    funext z
    by_cases hz : z.1 ∈ Ioc (0:ℝ≥0) T <;> simp [test,rev,Mild.onTime,A,hz]
  rw [h]
  exact (hp.comp (show Measurable (fun z : ℝ≥0 × ℝ => ((T:ℝ)+δ-z.1,z.2)) by
    fun_prop)).indicator (measurable_fst measurableSet_Ioc)

theorem slab_time {t : ℝ≥0} (ht : t ≤ T) (δ : ℝ) :
    (T:ℝ)+δ-t ∈ Icc δ ((T:ℝ)+δ) := by
  constructor <;> linarith [t.coe_nonneg,NNReal.coe_le_coe.mpr ht]

theorem test_bound (h : Profiles K e R δ T f q C) (j : ℕ) (z : ℝ≥0 × ℝ) :
    ‖test T δ (f j) z‖ ≤ max C 0 := by
  by_cases hz : z.1 ∈ Ioc (0:ℝ≥0) T
  · rw [test,Mild.onTime,indicator_of_mem hz]
    exact (h.bound j _ (slab_time hz.2 δ) z.2).trans (le_max_left ..)
  · rw [test,Mild.onTime,indicator_of_notMem hz,norm_zero]
    exact le_max_right ..

theorem test_good (h : Profiles K e R δ T f q C) (j : ℕ) :
    Mild.Good (test T δ (f j)) :=
  ⟨test_meas (h.meas j),max C 0,test_bound h j⟩

theorem test_limit (h : Profiles K e R δ T f q C) (z : ℝ≥0 × ℝ) :
    Tendsto (fun j => test T δ (f j) z) atTop (𝓝 (test T δ (V K e R) z)) := by
  by_cases hz : z.1 ∈ Ioc (0:ℝ≥0) T
  · simp only [test,Mild.onTime,indicator_of_mem hz,rev]
    exact h.limit _ (slab_time hz.2 δ) z.2
  · simp only [test,Mild.onTime,indicator_of_notMem hz]
    exact tendsto_const_nhds

theorem target_good (h : Profiles K e R δ T f q C) :
    Mild.Good (test T δ (V K e R)) := by
  refine ⟨test_meas ?_,max C 0,fun z => le_of_tendsto (test_limit h z).norm
    (Eventually.of_forall fun j => test_bound h j z)⟩
  change Measurable (fun z : ℝ × ℝ => V K e R z.1 z.2)
  unfold V square
  fun_prop

/-- The J used both in the stopped equation and in convergence. -/
def J (sol : SchemePath (.white W) r.scheme γ μ X a) (T : ℝ≥0) (δ : ℝ)
    (n : ℕ) (f : ℕ → Shape) (j : ℕ) (t : ℝ≥0) :=
  (clipped sol T n).noise t (test T δ (f j))

theorem target_field (r : Regularization 2) (γ K e R δ : ℝ)
    (T : ℝ≥0) (a : Paths.Field Ω) (n : ℕ) :
    Gaussian.integrand 1 (RegularizedBounds.clip (cut a T n) (amplitude r.scheme γ a))
      (test T δ (V K e R)) = signal r γ K e R δ T a n := by
  funext t ω y
  have hc := cut_le a T n ω
  by_cases h : t ≤ cut a T n ω
  · by_cases ht : 0 < t
    · simp [Gaussian.integrand,RegularizedBounds.clip,test,rev,Mild.onTime,indicator,
        signal,stopField,ht,h,h.trans hc,mul_comm]
      symm
      exact ite_eq_left ⟨ht,WithTop.coe_le_coe.mpr h⟩
    · simp [Gaussian.integrand,test,Mild.onTime,indicator,signal,stopField,ht]
  · simp [Gaussian.integrand,RegularizedBounds.clip,signal,stopField,h]
    symm
    exact ite_eq_right (fun h' => h (WithTop.coe_le_coe.mp h'.2))

theorem integral_ext {A B : ℝ≥0 → Ω → ℝ → ℝ}
    (W : WhiteNoise P F) (pa : PredictableField F A) (la : LocallySquareIntegrable P A)
    (pb : PredictableField F B) (lb : LocallySquareIntegrable P B) (he : A = B) :
    localIntegral W pa la = localIntegral W pb lb := by
  subst B
  rfl

theorem target_noise (ok : RootAux.Admissible 2 γ)
    (sol : SchemePath (.white W) r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (h : Profiles K e R δ T f q C) (n : ℕ) (t : ℝ≥0) :
    (clipped sol T n).noise t (test T δ (V K e R)) =
      actualNoise ok sol hk he hd R T n t := by
  funext ω
  simp only [Shift.WhiteInput.noise,dite_eq_left (target_good h),actualNoise,scalar]
  exact congrArg (fun z : ℝ≥0 → Ω → ℝ => Real.sqrt 2 * z t ω)
    (integral_ext W _ _ _ _ (target_field r γ K e R δ T a n))

theorem noise_limit (ok : RootAux.Admissible 2 γ)
    (sol : SchemePath (.white W) r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (h : Profiles K e R δ T f q C) (n : ℕ) :
    NoiseLimit P T δ (J sol T δ n f) (actualNoise ok sol hk he hd R T n) := by
  intro s _
  rw [← target_noise ok sol hk he hd h n]
  exact (clipped sol T n).noise_limit
    (f:=fun j => test T δ (f j)) (fun j => (test_good h j).1)
    (test_bound h) (target_good h) (test_limit h) _

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.White
