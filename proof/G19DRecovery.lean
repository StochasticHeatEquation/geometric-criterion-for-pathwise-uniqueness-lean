import Actual.JointInput
import Unified.DotTakeover.Survival.G19BTriple

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ}
    [IsProbabilityMeasure Q] {J : Filtration ℝ≥0 l} {p : Λ → Ω}
    {a : Stable.Index} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {U : Paths.Process Ω} {u : Paths.Field Ω}

open scoped CompactlySupported
variable {v g : Paths.Field Ω} {α : ℝ} {H : ℝ≥0 → Test → Ω → ℝ}

/-- Coefficient of the added layer, including the zero branch. -/
def source (α γ : ℝ) (u v : Paths.Field Ω) : Paths.Field Ω :=
  fun t w y => rootAmp α (α*γ) (u t w y) (v t w y)

theorem coefficient_exact (ha : 0 < α) (hg : 1/α ≤ γ) (x z : ℝ≥0) :
    (rootAmp α (α*γ) x z : ℝ)^α = ((x:ℝ)+z)^(α*γ) - (x:ℝ)^(α*γ) ∧
    (z : ℝ)^(α*γ) ≤ (rootAmp α (α*γ) x z : ℝ)^α := by
  have hj := (div_le_iff₀' ha).mp hg
  refine ⟨?_,amp_lower ha hj _ _⟩
  rw [amp_power ha hj,mix_power hj,NNReal.coe_add,max_eq_left]
  exact sub_nonneg.mpr (Real.rpow_le_rpow x.coe_nonneg (le_add_of_nonneg_right z.coe_nonneg)
    (zero_le_one.trans hj))

theorem raw_inputs (ha : 1 < α) (hb : α ≤ 2) (hg : 1/α ≤ γ) (hk : γ < 1)
    (pv : Paths.PredictableField F.predictable v) (lv : LocalField P v) :
    Inputs P F α γ v := by
  have ha0 := zero_lt_one.trans ha
  have hj := (div_le_iff₀' ha0).mp hg
  have hj' : α*γ ≤ 2 := by nlinarith
  refine ⟨(div_nonneg zero_le_one ha0.le).trans hg,pv,?_⟩
  filter_upwards [lv] with w hw T
  apply lt_of_le_of_lt _ (ENNReal.add_lt_top.mpr (hw T))
  have hm : Measurable (SHEClosed.Weighted.field v w) :=
    (SHEClosed.Weighted.field_measurable F pv).comp ((measurable_const (a:=w)).prodMk measurable_id)
  rw [← lintegral_add_left hm.coe_nnreal_ennreal]
  apply lintegral_mono
  intro z
  change (SHEClosed.Weighted.field v w z : ℝ≥0∞)^(α*γ) ≤ _
  rcases le_total (SHEClosed.Weighted.field v w z : ℝ≥0∞) 1 with h|h
  · apply le_trans _ (le_add_of_nonneg_right zero_le)
    simpa using ENNReal.rpow_le_rpow_of_exponent_ge h hj
  · apply le_trans _ (le_add_of_nonneg_left zero_le)
    simpa only [ENNReal.rpow_two] using ENNReal.rpow_le_rpow_of_exponent_le h hj'

theorem local_source (ha : 1 < α) (hb : α ≤ 2) (hg : 1/α ≤ γ) (hk : γ < 1)
    (hu : Inputs P F α γ u) (pv : Paths.PredictableField F.predictable v)
    (lv : LocalField P v) : Inputs P F α 1 (source α γ u v) := by
  have hj := (div_le_iff₀' (zero_lt_one.trans ha)).mp hg
  have hj0 := zero_le_one.trans hj
  refine ⟨zero_le_one,?_,?_⟩
  · let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact amp_meas (u := fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2)
      (v := fun p => v p.1.1 p.1.2 p.2) hu.predictable pv α (α*γ)
  filter_upwards [hu.finite,(raw_inputs ha hb hg hk pv lv).finite] with w h1 h2 T
  have hpow : Measurable (Clock.power u (α*γ) w) :=
    (((SHEClosed.Weighted.field_measurable F hu.predictable).comp
      ((measurable_const (a:=w)).prodMk measurable_id)).coe_nnreal_ennreal).pow_const _
  let c := (2:ℝ≥0∞)^(α*γ)
  have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hj0 (by norm_num)
  have hfin := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (ENNReal.add_lt_top.mpr ⟨h1 T,h2 T⟩)
  rw [← lintegral_add_left hpow,← lintegral_const_mul' c _ hc] at hfin
  apply lt_of_le_of_lt (lintegral_mono ?_) hfin
  intro z
  rw [mul_one]
  refine (amp_upper (zero_lt_one.trans ha) hj (u z.1.toNNReal w z.2)
    (v z.1.toNNReal w z.2)).trans ?_
  rw [ENNReal.coe_add]
  exact ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hj0

variable [F.IsComplete P] [F.IsRightContinuous] {δ : FiniteMeasure ℝ}

theorem recover_white {B : WhiteNoise P F} (pv : Paths.PredictableField F.predictable v)
    (lv : LocalField P v) (pg : Paths.PredictableField F.predictable g)
    (L : Gaussian.Multiplier B 1 g) (eq : Averaged P δ v L.noise) :
    ∃ Z : Paths.Process Ω, Paths.WeakData P F 2 δ Z v ∧
      (∀ᵐ w ∂P, ∀ t, (Z t w).toMeasure.real univ = total δ L.noise w t) ∧
      ∀ f, ∀ hf : Gaussian.IsTest f, Gaussian.WeakIdentity B 1 δ Z g pg f hf := by
  have r : Realized P F 2 g L.noise := Or.inl ⟨rfl,B,L,rfl⟩
  obtain ⟨Z,z,mass,hy,_⟩ := reconstruct pv lv r (white_tests L) eq
  refine ⟨Z,z,mass,fun f hf => ?_⟩
  obtain ⟨hd,hw⟩ := equation z lv hy f hf
  obtain ⟨C,hC⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have ok : Good (fun p => f p.2) :=
    ⟨hf.1.continuous.measurable.comp measurable_snd,C,fun p => hC p.2⟩
  refine ⟨hd,L.testLocal ok,?_⟩
  simp only [Gaussian.Multiplier.noise,dite_eq_left ok] at hw
  exact hw

theorem recover_marked (D : MarkedPRM a P F) (pv : Paths.PredictableField F.predictable v)
    (lv : LocalField P v) (ig : Inputs P F a.val 1 g)
    (h : ∀ f, Good f → Stable.Compensated D (Stable.timeMarkField 1 g f)
      (fun t => H t f) ∧ Adapted F (fun t => H t f) ∧ ∀ w, IsCadlag fun t => H t f w)
    (eq : Averaged P δ v H) :
    ∃ Z : Paths.Process Ω, Paths.WeakData P F a.val δ Z v ∧
      (∀ᵐ w ∂P, ∀ t, (Z t w).toMeasure.real univ = total δ H w t) ∧
      ∀ f, Gaussian.IsTest f → Stable.LocalIdentity D 1 δ Z g f := by
  have r : Realized P F a.val g H := Or.inr ⟨a,D,rfl,h⟩
  obtain ⟨Z,z,mass,hy,_⟩ := reconstruct pv lv r (stable_tests ig (fun f t => H t f) h) eq
  refine ⟨Z,z,mass,fun f hf => ?_⟩
  obtain ⟨hd,hw⟩ := equation z lv hy f hf
  obtain ⟨C,hC⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have ok : Good (fun p => f p.2) :=
    ⟨hf.1.continuous.measurable.comp measurable_snd,C,fun p => hC p.2⟩
  exact ⟨hd,fun t => H t (fun p => f p.2),(h _ ok).1,hw⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.source
#print axioms SHEUnified.Group19.Triangle.source
#check @SHEUnified.Group19.Triangle.coefficient_exact
#print axioms SHEUnified.Group19.Triangle.coefficient_exact
#check @SHEUnified.Group19.Triangle.raw_inputs
#print axioms SHEUnified.Group19.Triangle.raw_inputs
#check @SHEUnified.Group19.Triangle.local_source
#print axioms SHEUnified.Group19.Triangle.local_source
#check @SHEUnified.Group19.Triangle.recover_white
#print axioms SHEUnified.Group19.Triangle.recover_white
#check @SHEUnified.Group19.Triangle.recover_marked
#print axioms SHEUnified.Group19.Triangle.recover_marked
