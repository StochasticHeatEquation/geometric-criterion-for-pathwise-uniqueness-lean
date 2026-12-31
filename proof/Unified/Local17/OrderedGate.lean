import Unified.Local17.OrderedHeat
import Unified.Local17.SplitEighth

/-! Convert an ordered survival coupling at one ratio into the ordered
oscillation estimate. The event G is where the interior difference
has disappeared. The residual exterior cost is a first moment. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

def gap (μ ν : FM) := moment (variation μ ν) 128
def loadPair (μ ν : FM) := 1 + moment μ 128 + moment ν 128
def charge (μ ν : FM) := loadPair μ ν ^ (1/2:ℝ) * gap μ ν ^ (1/8:ℝ)
def priceH (b k : ℝ) := 1 + b ^ (-k) * Real.sqrt 128

theorem load_one (μ ν : FM) : 1 ≤ loadPair μ ν := by
  unfold loadPair
  linarith [tail_nonneg μ 128,tail_nonneg ν 128]

theorem gap_pos {μ ν : FM} (h : μ ≠ ν) : 0 < gap μ ν := by
  have nz : variation μ ν ≠ 0 := by
    intro e
    have a := le_variation_add μ ν
    have b := le_variation_add ν μ
    rw [variation_symm ν μ] at b
    simp only [e,FiniteMeasure.toMeasure_zero,zero_add] at a b
    exact h (Subtype.ext (le_antisymm a b))
  exact moment_pos ⟨variation μ ν,nz⟩ (by norm_num : (0:ℝ)<128)

theorem wide_sqrt (μ : FM) {H : ℝ} (hh : 1 ≤ H) (le : moment μ 128 ≤ H) :
    wide μ ≤ H ^ (1/2:ℝ) := by
  rw [← restore_V]
  by_cases h : μ = 0
  · rw [h,restoreZero_zero]
    exact Real.rpow_nonneg (zero_le_one.trans hh) _
  let x : State := ⟨μ,h⟩
  change restoreZero 0 V x.val ≤ _
  rw [restoreZero_val]
  exact (weight_le yp zn (1/4) 8 x).trans
    ((Real.rpow_le_rpow (yp x).le le (by norm_num : (0:ℝ) ≤ 1/4)).trans
      (Real.rpow_le_rpow_of_exponent_le hh (by norm_num)))

theorem restore_size {N : ℝ} {f : State → ℝ} (dom : ∀ x, |f x| ≤ N * V x) (μ : FM) :
    |restoreZero 0 f μ| ≤ N * wide μ := by
  rw [← restore_V]
  by_cases h : μ = 0
  · simp [h]
  let x : State := ⟨μ,h⟩
  change |restoreZero 0 f x.val| ≤ N * restoreZero 0 V x.val
  rw [restoreZero_val,restoreZero_val]
  exact dom x

def orderedStep (K : Law) (k b η C : ℝ) (μ ν : FM) :=
  ∃ p : Measure (FM × FM), IsProbabilityMeasure p ∧
    p.map Prod.fst = full K k b μ ∧ p.map Prod.snd = full K k b ν ∧
    (∀ᵐ w ∂p, (w.2 : Measure ℝ) ≤ (w.1 : Measure ℝ)) ∧
    ∃ G : Set (FM × FM), MeasurableSet G ∧
      (∫ w in G, gap w.1 w.2 ∂p) ≤ η^8 * gap μ ν ∧ p.real Gᶜ ≤ C * gap μ ν

def survivalGate (K : Law) (k b : ℝ) := ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
  ∀ μ ν : FM, (ν : Measure ℝ) ≤ (μ : Measure ℝ) → μ ≠ ν → orderedStep K k b η C μ ν

variable {K : Law} {b k η C S N : ℝ} {μ ν : FM} {f : State → ℝ}

theorem ordered_smooth (hb : b ∈ Ioc (0:ℝ) 1) (heat : ∀ μ, heatRead K b μ)
    (he : 0 < η) (pair : (ν : Measure ℝ) ≤ (μ : Measure ℝ)) (ne : μ ≠ ν)
    (step : orderedStep K k b η C μ ν) (mf : Measurable f)
    (hn : 0 ≤ N) (hs : 0 ≤ S) (dom : ∀ x, |f x| ≤ N * V x)
    (osc : Osc (modulus Y cost (1/8)) f S) :
    let g := act (full K k b) (restoreZero 0 f)
    |g μ - g ν| ≤ (η*(priceH b k+2)*S + 2*(priceH b k+1+C)*N) * charge μ ν := by
  obtain ⟨p,prob,u,v,ord,G,mg,small,bad⟩ := step
  have i (x : FM) : Integrable (restoreZero 0 f) (full K k b x) :=
    ((wide_integrable hb.1 x (heat x) k).const_mul N).mono'
      (restore_meas mf).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        exact restore_size dom y)
  have ma := restore_meas mf
  let A := fun w : FM × FM => |restoreZero 0 f w.1 - restoreZero 0 f w.2|
  have ix := i μ
  have iy := i ν
  rw [← u,integrable_map_measure ma.aestronglyMeasurable measurable_fst.aemeasurable] at ix
  rw [← v,integrable_map_measure ma.aestronglyMeasurable measurable_snd.aemeasurable] at iy
  have av : |act (full K k b) (restoreZero 0 f) μ - act (full K k b) (restoreZero 0 f) ν| ≤
      ∫ w, A w ∂p := by
    rw [act,act,← u,← v,integral_map measurable_fst.aemeasurable ma.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable ma.aestronglyMeasurable]
    change |(∫ w, (restoreZero 0 f ∘ Prod.fst) w ∂p) -
      ∫ w, (restoreZero 0 f ∘ Prod.snd) w ∂p| ≤ _
    rw [← integral_sub ix iy]
    exact abs_integral_le_integral_abs
  obtain ⟨ih,eh⟩ := height_mean hb (heat μ) (heat ν) measurable_fst measurable_snd u v
  obtain ⟨id',_,_⟩ := distance_mean hb (heat μ) (heat ν) measurable_fst measurable_snd u v pair ord
  have crude (x y : FM) :
      |restoreZero 0 f x - restoreZero 0 f y| ≤ 2*N * loadPair x y ^ (1/2:ℝ) := by
    have a := wide_sqrt x (load_one x y) (by unfold loadPair; linarith [tail_nonneg y 128])
    have c := wide_sqrt y (load_one x y) (by unfold loadPair; linarith [tail_nonneg x 128])
    refine (abs_sub _ _).trans ?_
    rw [two_mul,add_mul]
    exact add_le_add ((restore_size dom x).trans (mul_le_mul_of_nonneg_left a hn))
      ((restore_size dom y).trans (mul_le_mul_of_nonneg_left c hn))
  refine av.trans (split_eighth (X := fun w : FM × FM => loadPair w.1 w.2)
    (Y := fun w => gap w.1 w.2) (B := priceH b k) (A := A)
    (zero_lt_one.trans_le (load_one μ ν)) (gap_pos ne) he hs hn ih id' (ix.sub iy).abs
    (fun w => zero_le_one.trans (load_one _ _)) (fun _ => tail_nonneg _ _)
    eh mg small bad ?_ (fun w => crude w.1 w.2))
  intro w
  exact (restore_osc osc w.1 w.2).trans_eq (mul_assoc _ _ _)

end Unified.Local17.Physical

#check Unified.Local17.Physical.gap
#print axioms Unified.Local17.Physical.gap
#check Unified.Local17.Physical.loadPair
#print axioms Unified.Local17.Physical.loadPair
#check Unified.Local17.Physical.charge
#print axioms Unified.Local17.Physical.charge
#check Unified.Local17.Physical.priceH
#print axioms Unified.Local17.Physical.priceH
#check Unified.Local17.Physical.load_one
#print axioms Unified.Local17.Physical.load_one
#check Unified.Local17.Physical.gap_pos
#print axioms Unified.Local17.Physical.gap_pos
#check Unified.Local17.Physical.wide_sqrt
#print axioms Unified.Local17.Physical.wide_sqrt
#check Unified.Local17.Physical.restore_size
#print axioms Unified.Local17.Physical.restore_size
#check Unified.Local17.Physical.orderedStep
#print axioms Unified.Local17.Physical.orderedStep
#check Unified.Local17.Physical.survivalGate
#print axioms Unified.Local17.Physical.survivalGate
#check Unified.Local17.Physical.ordered_smooth
#print axioms Unified.Local17.Physical.ordered_smooth
