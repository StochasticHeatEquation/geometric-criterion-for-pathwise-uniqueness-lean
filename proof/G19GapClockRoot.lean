import Unified.DotTakeover.Zoom18.OrdinaryImports
import Unified.DotTakeover.Survival.G19OriginalPaths
import G19CClock
import Unified.Local16.RegBoundsActual

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open SHEClosed.Actual.Tight.Series SHEClosed.Actual.Regularity
open RegularizedBounds
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X U Z : Paths.Process Ω} {x u z : Paths.Field Ω} {ν δ μ : FM} {α γ : ℝ}

/-- The original power equation can be read in the scheme conventions
without changing any realization of its driver. -/
theorem white_as_power_path {W : WhiteNoise P F}
    (s : Gaussian.WeakSolution W γ μ X x) : WhitePath W .power γ μ X x := by
  refine ⟨s.admissible,s.paths,?_⟩
  intro f hf
  have e : Gaussian.integrand 1 (SHEClosed.Actual.amplitude (.power (α:=2)) γ x)
      (fun q => f q.2) = Gaussian.integrand γ x (fun q => f q.2) := by
    funext t w y
    simp only [Gaussian.integrand,SHEClosed.Actual.amplitude,Real.rpow_one]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
  have h := s.equation f hf
  unfold Gaussian.WeakIdentity at h ⊢
  dsimp only at h ⊢
  simp only [e]
  exact h

theorem marked_as_power_path {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (s : Stable.LocalWeakSolution D γ μ X x) : MarkedPath D .power γ μ X x := by
  refine ⟨s.admissible,s.paths,?_⟩
  intro f hf
  have e : (fun q : Ω × Stable.Point => Stable.markField 1
      (SHEClosed.Actual.amplitude (.power (α:=a.val)) γ x) f q.1 q.2) =
      (fun q => Stable.markField γ x f q.1 q.2) := by
    funext q
    simp only [Stable.markField,SHEClosed.Actual.amplitude,Real.rpow_one]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
  unfold Stable.LocalIdentity
  rw [e]
  exact s.equation f hf

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem power_path_root {b : Paths.Field Ω} {B : ℝ≥0}
    (en : Energy P α γ x b B) : RootMoment P α b := by
  intro T
  have h : (∫⁻ w, physicalRoot α b T w ∂P) < ∞ :=
    (le_add_self.trans (en.bound T)).trans_lt (lt_top_iff_ne_top.mpr (en.finite T))
  simpa only [physical_root_eq] using h

theorem gap_value_upper (ha : 0 < α) (hj : 1 ≤ α * γ) (u z : ℝ≥0) :
    (rootAmp α (α*γ) u z : ℝ≥0∞)^α ≤
      ((((u:ℝ) + (z:ℝ))^γ).toNNReal : ℝ≥0∞)^α := by
  refine (amp_upper ha hj u z).trans_eq ?_
  rw [← ENNReal.coe_rpow_of_nonneg _ (zero_le_one.trans hj),
    ← ENNReal.coe_rpow_of_nonneg _ ha.le]
  apply congrArg ((↑) : ℝ≥0 → ℝ≥0∞)
  apply NNReal.eq
  rw [NNReal.coe_rpow,NNReal.coe_rpow,NNReal.coe_add,
    Real.coe_toNNReal _ (Real.rpow_nonneg (add_nonneg u.coe_nonneg z.coe_nonneg) _),
    ← Real.rpow_mul (add_nonneg u.coe_nonneg z.coe_nonneg),mul_comm γ α]

/- Bound the expected root itself using the accepted upper equation bound.
The left density z is the one used by the increment equation. -/
omit [F.IsComplete P] [F.IsRightContinuous] in
theorem gap_root_of_upper
    (ha : 0 < α) (hj : 1 ≤ α * γ)
    (hx : Paths.PathData P F α (ν+δ) X x) (hu : Paths.PathData P F α ν U u)
    (split : ∀ᵐ w ∂P, ∀ t, X t w = U t w + Z t w)
    (pz : Paths.PredictableField F.predictable z) (lz : Paths.RepresentsLeft P Z z)
    (en : RootMoment P α (SHEClosed.Actual.amplitude (.power (α:=α)) γ x)) :
    RootMoment P α (gapAmplitude α (α*γ) u z) := by
  have add : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))), ∀ᵐ y ∂volume,
      x p.2.toNNReal p.1 y = u p.2.toNNReal p.1 y + z p.2.toNNReal p.1 y := by
    filter_upwards [hx.leftDensity,hu.leftDensity,lz,
      Measure.quasiMeasurePreserving_fst.ae hx.cadlag,
      Measure.quasiMeasurePreserving_fst.ae hu.cadlag,
      Measure.quasiMeasurePreserving_fst.ae split,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)]
      with p ex eu ez cx cu es pos
    exact density_sum (gap_section hx.predictable _ _) (gap_section hu.predictable _ _)
      (gap_section pz _ _)
      (congrArg FiniteMeasure.toMeasure (gap_left cx cu es (Real.toNNReal_pos.mpr pos))) ex eu ez
  intro T
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (en T)
  filter_upwards [Measure.ae_ae_of_ae_prod add] with w hw
  have eq : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ y ∂volume,
      x s.toNNReal w y = u s.toNNReal w y + z s.toNNReal w y :=
    ae_restrict_of_ae_restrict_of_subset (fun _ hs => hs.1) hw
  have m : Measurable (fun q : ℝ × ℝ => ((q.1,w),q.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have ae : ∀ᵐ q ∂Clock.spaceTime T,
      x q.1.toNNReal w q.2 = u q.1.toNNReal w q.2 + z q.1.toNNReal w q.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun ((gap_spacetime hx.predictable).comp m)
      (((gap_spacetime hu.predictable).add (gap_spacetime pz)).comp m))).mpr eq
  apply ENNReal.rpow_le_rpow _ (one_div_pos.mpr ha).le
  apply lintegral_mono_ae
  filter_upwards [ae] with q hq
  simp only [Clock.power,gapAmplitude,SHEClosed.Actual.amplitude,hq,NNReal.coe_add]
  exact gap_value_upper ha hj _ _

theorem white_gap_expected_root {A W : WhiteNoise P F}
    (top : Gaussian.WeakSolution A γ (ν+δ) X x) (low : Gaussian.WeakSolution W γ ν U u)
    (split : ∀ᵐ w ∂P, ∀ t, X t w = U t w + Z t w)
    (pz : Paths.PredictableField F.predictable z) (lz : Paths.RepresentsLeft P Z z) :
    RootMoment P 2 (gapAmplitude 2 (2*γ) u z) := by
  have en := (Local16.white_regularized_bounds (white_as_power_path top) le_rfl).1.energy
  exact gap_root_of_upper (by norm_num) ((div_le_iff₀' (by norm_num : (0:ℝ)<2)).mp
    top.admissible.1) (gaussian_paths top) (gaussian_paths low) split pz lz (power_path_root en)

theorem marked_gap_expected_root {a : Stable.Index} {A D : Stable.MarkedPRM a P F}
    (top : Stable.LocalWeakSolution A γ (ν+δ) X x) (low : Stable.LocalWeakSolution D γ ν U u)
    (split : ∀ᵐ w ∂P, ∀ t, X t w = U t w + Z t w)
    (pz : Paths.PredictableField F.predictable z) (lz : Paths.RepresentsLeft P Z z) :
    RootMoment P a.val (gapAmplitude a.val (a.val*γ) u z) := by
  have ha := zero_lt_one.trans a.property.1
  have en := (Local16.marked_regularized_bounds (marked_as_power_path top) le_rfl).1.energy
  exact gap_root_of_upper ha ((div_le_iff₀' ha).mp top.admissible.1)
    (stable_paths top) (stable_paths low) split pz lz (power_path_root en)

end SHEUnified.Group19
end

#check @SHEUnified.Group19.white_as_power_path
#print axioms SHEUnified.Group19.white_as_power_path
#check @SHEUnified.Group19.marked_as_power_path
#print axioms SHEUnified.Group19.marked_as_power_path
#check @SHEUnified.Group19.power_path_root
#print axioms SHEUnified.Group19.power_path_root
#check @SHEUnified.Group19.gap_value_upper
#print axioms SHEUnified.Group19.gap_value_upper
#check @SHEUnified.Group19.gap_root_of_upper
#print axioms SHEUnified.Group19.gap_root_of_upper
#check @SHEUnified.Group19.white_gap_expected_root
#print axioms SHEUnified.Group19.white_gap_expected_root
#check @SHEUnified.Group19.marked_gap_expected_root
#print axioms SHEUnified.Group19.marked_gap_expected_root
