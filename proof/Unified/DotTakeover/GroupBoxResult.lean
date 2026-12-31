import Unified.DotTakeover.GroupBoxHeat

/- Uniform in the deterministic starting measure and in the realization.
   The profile here is literally the profile of Actual.DensityEstimates. -/
open MeasureTheory Set SheTheorem Unified Unified.Mild Unified.Translation SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted Filter Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.BoxClock
open SHEClosed.Actual.Regularity
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {a γ k C L H t R x z η : ℝ} {T : ℝ≥0} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

variable {I : Set ℝ}

def boundRadius (hI : IsCompact I) : ℝ := hI.isBounded.exists_norm_le.choose

theorem radius_bound (hI : IsCompact I) (hx : x ∈ I) : |x| ≤ boundRadius hI := by
  simpa only [Real.norm_eq_abs,boundRadius] using hI.isBounded.exists_norm_le.choose_spec x hx

def constant (a γ L t η C B : ℝ) (hI : IsCompact I) :=
  let R := boundRadius hI
  let M := diffCost L t (scaling a γ) γ C a (η/a) R
  max (peak L t R) (B * M^(1/a:ℝ) + heatCost L t R)

structure Statement (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (ht : 0 < T) (I : Set ℝ) (H K : ℝ) : Prop where
  nonneg : 0 ≤ K
  measurable : Measurable[(borel ℝ).prod (F T)] (Function.uncurry (profile X ht))
  density : ∀ᵐ ω ∂P, (X T ω : Measure ℝ) = Paths.densityMeasure (fun x => profile X ht x ω)
  integrable : ∀ x, Integrable (fun ω => (profile X ht x ω : ℝ)) P
  mean : ∀ x ∈ I, (∫ ω, (profile X ht x ω : ℝ) ∂P) ≤ K
  increments : ∀ x ∈ I, ∀ z ∈ I, |x-z| ≤ 1 →
    (∫ ω, |(profile X ht x ω : ℝ) - profile X ht z ω| ∂P) ≤ K * |x-z|^H

omit [IsProbabilityMeasure P] in
theorem Statement.sup_mean {ht : 0 < T} {K : ℝ} (h : Statement P F X ht I H K)
    (hi : I.Nonempty) :
    sSup ((fun x => ∫ ω, (profile X ht x ω : ℝ) ∂P) '' I) ≤ K :=
  csSup_le (hi.image _) (by rintro _ ⟨x,hx,rfl⟩; exact h.mean x hx)

theorem from_path (path : Paths.WeakData P F a μ X u) (hL : mass μ ≤ L)
    (ht : 0 < T) (ht' : T < 1) (hI : IsCompact I)
    (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hη : 0 < η) (hη' : η < min a (3-a))
    (density : ∀ᵐ ω ∂P, (X T ω : Measure ℝ) = Paths.densityMeasure (fun x => profile X ht x ω))
    {qs : Set ℝ} {E : ℝ → ℝ}
    (terminal : ∀ x, TerminalResult P X μ ht x (scaling a γ) γ qs E)
    (smoothing : ∀ S, ∃ J, Operator P X S J ∧ SmoothedBound P μ J S (scaling a γ) γ (a*γ) C)
    (hc : 0 ≤ C) {B : ℝ} (hb : 0 ≤ B)
    (hn : ∀ x z, (∀ᵐ ω ∂P, incrementClock u a γ T x z ω ≠ ∞) →
      eLpNorm (fun ω => noisePart μ X ht x ω - noisePart μ X ht z ω) (ENNReal.ofReal (1:ℝ)) P ≤
        ENNReal.ofReal B * (∫⁻ w,incrementClock u a γ T x z w ^ ((1:ℝ)/a) ∂P) ^ (1/(1:ℝ):ℝ)) :
    Statement P F X ht I (η/a) (constant a γ L T η C B hI) := by
  have ht₀ := NNReal.coe_pos.mpr ht
  have ht₁ : (T:ℝ) ≤ 1 := by exact_mod_cast ht'.le
  have ha0 := zero_lt_one.trans ha
  have hj : a*γ < a := by simpa using mul_lt_mul_of_pos_left hg' ha0
  have hk : 0 < scaling a γ := div_pos (by linarith) (by linarith)
  have hH : 0 < η/a := by positivity
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hη'
  have hH' : η/a < min 1 ((3-a)/a) :=
    lt_min ((div_lt_one ha0).mpr h1) ((div_lt_div_iff_of_pos_right ha0).mpr h2)
  let R := boundRadius hI
  have hm := diffCost_nonneg L (scaling a γ) γ a (η/a) R ht₀ hc
  refine ⟨(peak_nonneg L R ht₀).trans (le_max_left _ _),profile_measurable path.adapted ht,
    density,fun x => (terminal x).integrable,?_,?_⟩
  · intro x hx
    rw [(terminal x).mean]
    exact (heat_peak hL ht₀ (by linarith) (radius_bound hI hx)).trans (le_max_left _ _)
  intro x hx z hz hd
  have hX := radius_bound hI hx
  have hZ := radius_bound hI hz
  have hA := mean_clock path hL ht₀ ht₁ ha ha' hg hg' smoothing hk hc hH hH' hX hZ
  have hN := first_moment path ht ha hg hb hm hA (hn x z)
  refine (profile_first ht (by positivity) (terminal x).integrable (terminal z).integrable hN
    (heat_difference hL ht₀ ht₁ (lt_min_iff.mp hH').1.le hX hZ hd)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}

theorem gaussian_box_spatial_increments (h : Gaussian.WeakSolution W γ μ X u)
    (hL : mass μ ≤ L) (ht : 0 < T) (ht' : T < 1) (hI : IsCompact I)
    (hη : 0 < η) (hη' : η < min 2 (3-2)) :
    Statement P F X ht I (η/2)
      (constant 2 γ L T η (whiteBound γ (2*γ)) ((whiteC 1)^(1/(1:ℝ):ℝ)).toReal hI) := by
  have hj : 1 ≤ 2*γ := by linarith [h.admissible.1]
  exact from_path h.paths hL ht ht' hI (by norm_num) le_rfl h.admissible.1 h.admissible.2
    hη hη' (gaussian_density h ht) (fun x => ((gaussian_terminal h ht).2 x).1)
    (gaussian_smoothed h hj) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (fun _ _ => gaussian_moment h ht le_rfl)

theorem stable_box_spatial_increments (h : Stable.LocalWeakSolution D γ μ X u)
    (hL : mass μ ≤ L) (ht : 0 < T) (ht' : T < 1) (hI : IsCompact I)
    (hη : 0 < η) (hη' : η < min α.val (3-α.val)) :
    Statement P F X ht I (η/α.val) (constant α.val γ L T η
      (jumpBound α γ (α.val*γ)) ((jumpC α 1)^(1/(1:ℝ):ℝ)).toReal hI) := by
  have ha0 := zero_lt_one.trans α.property.1
  have hj := (div_le_iff₀' ha0).mp h.admissible.1
  have hj' : α.val*γ < α.val := by simpa using mul_lt_mul_of_pos_left h.admissible.2 ha0
  exact from_path h.paths hL ht ht' hI α.property.1 α.property.2.le h.admissible.1 h.admissible.2
    hη hη' (stable_density h ht) (fun x => ((stable_terminal h ht).2 x).1)
    (stable_smoothed h hj hj') ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (fun _ _ => stable_moment h ht le_rfl α.property.1)

end SHEClosed.Actual.BoxClock
#print axioms SHEClosed.Actual.BoxClock.gaussian_box_spatial_increments
#print axioms SHEClosed.Actual.BoxClock.stable_box_spatial_increments
#print axioms SHEClosed.Actual.BoxClock.Statement.sup_mean
