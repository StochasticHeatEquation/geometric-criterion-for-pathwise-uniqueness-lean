import Unified.VisitPair.Original
import Unified.VisitPair.Restart
import SignedIdentity

/- Exact change of units on the input and the two observed measures.
Only the physical input is sampled.  No distributional coupling is selected. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal
namespace Unified.VisitPair
open Local18.Focus

def weight (u k : ℝ) := u ^ (k + 1/2)
def site (u x : ℝ) := ball x (sqrt u)
def background (u k x H C₂ : ℝ) := {μ : State | heat ((2*H+4)*u) x μ ≤ C₂*u^k}

variable {u k x H : ℝ}
theorem weight_pos (hu : 0 < u) (k : ℝ) : 0 < weight u k :=
  rpow_pos_of_pos hu _

theorem site_preimage (hu : 0 < u) (x : ℝ) :
    (fun z : ℝ => (z-x)/sqrt u) ⁻¹' unit = site u x := by
  ext z
  change (0-1 < (z-x)/sqrt u ∧ (z-x)/sqrt u < 0+1) ↔
    (x-sqrt u < z ∧ z < x+sqrt u)
  rw [lt_div_iff₀ (sqrt_pos.mpr hu), div_lt_iff₀ (sqrt_pos.mpr hu)]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem focus_mass (hu : 0 < u) (k x : ℝ) (μ : State) {S : Set ℝ}
    (hs : MeasurableSet S) :
    mass S (focus u k x μ) =
      mass ((fun z : ℝ => (z-x)/sqrt u) ⁻¹' S) μ / weight u k := by
  change (zoomLaw μ.toMeasure u k x S).toReal = _
  rw [zoomLaw, smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) hs,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    show -k-1/2 = -(k+1/2) by ring, rpow_neg hu.le]
  conv_rhs => rw [div_eq_inv_mul]
  rfl

theorem focus_total (hu : 0 < u) (k x : ℝ) (μ : State) :
    total (focus u k x μ) = total μ / weight u k := by
  unfold total
  rw [focus_mass hu k x μ MeasurableSet.univ, preimage_univ]

theorem focus_ball (hu : 0 < u) (k x : ℝ) (μ : State) :
    mass unit (focus u k x μ) = mass (site u x) μ / weight u k := by
  rw [focus_mass hu k x μ unit_meas, site_preimage hu]

theorem focus_support (hu : 0 < u) (k x : ℝ) {ν : State}
    (h : ν.toMeasure (site u x)ᶜ = 0) : supported (focus u k x ν) := by
  change zoomLaw ν.toMeasure u k x (Icc (-1) 1)ᶜ = 0
  have sub : unit ⊆ Icc (-1) 1 := by
    intro y hy
    change 0 - 1 < y ∧ y < 0 + 1 at hy
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have e : ν.toMeasure ((fun z : ℝ => (z-x)/sqrt u) ⁻¹' (Icc (-1) 1)ᶜ) = 0 := by
    rw [← site_preimage hu x] at h
    exact measure_mono_null (preimage_mono (compl_subset_compl.mpr sub)) h
  rw [zoomLaw, smul_apply, smul_eq_mul,
    Measure.map_apply (by fun_prop) measurableSet_Icc.compl, e, mul_zero]

theorem focus_heat (hu : 0 < u) (hh : 0 < H) (k x : ℝ) (μ : State) :
    heat H 0 (focus u k x μ) = heat (H*u) x μ / u^k := by
  have h := CriticalGeometry.heatZoom μ hu hh k x 0
  rw [mul_zero,add_zero,rpow_neg hu.le,mul_comm u H] at h
  rw [div_eq_inv_mul]
  exact h

theorem focus_income (hu : 0 < u) (hh : 0 < H) (k x C c : ℝ) (I Y : State) :
    income unit (heat H 0) C c 1 (focus u k x I) (focus u k x Y) =
    (weight u k)⁻¹ * income (site u x) (heat (H*u) x) (C*u^k) c (weight u k) I Y := by
  unfold income diff
  rw [focus_heat hu hh, focus_ball hu, focus_ball hu, mul_one]
  simp only [div_le_iff₀ (rpow_pos_of_pos hu _), le_div_iff₀ (weight_pos hu k)]
  split <;> simp [mul_sub, div_eq_inv_mul]

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D} [IsProbabilityMeasure ρ]
    {f : State × D → State} {C₂ C c e : ℝ}

/-- The unit-coordinate premise of biased-first-sampling-visit, on the
same future input as the physical pair.  At local mass zero e is unchanged. -/
def UnitFirst (ρ : Measure D) (f : State × D → State)
    (u k x H C₂ C c e : ℝ) : Prop :=
  ∀ μ ν : State, heat (2*H+4) 0 (focus u k x μ) ≤ C₂ →
    supported (focus u k x ν) → total (focus u k x ν) ≤ 1 →
    c * total (focus u k x ν) - e ≤
      ∫ i, income unit (heat H 0) C c 1 (focus u k x (f (μ+ν,i)))
        (focus u k x (f (μ,i))) ∂ρ

omit [IsProbabilityMeasure ρ] in
theorem normalize_first (hu : 0 < u) (hh : 0 < H)
    (h : UnitFirst ρ f u k x H C₂ C c e) :
    NormalizedFirst ρ f (background u k x H C₂) (site u x)
      (heat (H*u) x) (C*u^k) c (weight u k) e := by
  intro μ hm ν hs hz
  have hm' : heat (2*H+4) 0 (focus u k x μ) ≤ C₂ := by
    rw [focus_heat hu (show 0 < 2*H+4 by linarith),div_le_iff₀ (rpow_pos_of_pos hu _)]
    exact hm
  have hz' : total (focus u k x ν) ≤ 1 := by
    rw [focus_total hu,div_le_one (weight_pos hu k)]
    exact hz
  have a := h μ ν hm' (focus_support hu k x hs) hz'
  simp_rw [focus_total hu,focus_income hu hh] at a
  exact a

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t : ℝ≥0} {X Y : Paths.Process Ω}
    {N : Ω → D} {z : ℝ}

def initialValue (P : Measure Ω) (X Y : Paths.Process Ω) (z : ℝ)
    (s : ℝ≥0) (u k x H C₂ : ℝ) :=
  ∫ ω in Y s ⁻¹' background u k x H C₂, piB X Y s (site u x) ω ∂Q P X Y z

def finalValue (P : Measure Ω) (X Y : Paths.Process Ω) (z : ℝ)
    (t : ℝ≥0) (u k x H C c : ℝ) :=
  ∫ ω in window Y t (site u x) (heat (H*u) x) (C*u^k) c (weight u k),
    piB X Y t (site u x) ω ∂Q P X Y z

def gridLoss (P : Measure Ω) (X Y : Paths.Process Ω) (z u k c e : ℝ) :=
  loss c (weight u k) e z ((Q P X Y z).real (exceed X Y (weight u k)))
    ((Q P X Y z).real (exceed X Y (c/2*weight u k)))

theorem grid_point (p : Pair P F X Y z) (r : Cut P ρ X Y s t N f)
    (hs : s ≤ 2) (ht : t ≤ 2) (hz : 0 < z)
    (hu : 0 < u) (hh : 0 < H) (hc : 0 < c) (he : 0 ≤ e)
    (h : UnitFirst ρ f u k x H C₂ C c e) :
    c * initialValue P X Y z s u k x H C₂ - gridLoss P X Y z u k c e ≤
      finalValue P X Y z t u k x H C c :=
  biased_first_point p r hs ht hz
    (measurableSet_le (meas_heat _ _) measurable_const) measurableSet_Ioo
    (meas_heat _ _) hc (weight_pos hu k) he (normalize_first hu hh h)

end Unified.VisitPair
