import L14Increment.Balance
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}


namespace Band
variable (J : Band a k α) (D : MarkedPRM a P F)

theorem value_back (hx : Paths.PredictableField F.predictable x) (f : Resolve.Probe) (γ r : ℝ)
    {s : ℝ≥0} (hst : s ≤ t) (ht : t < N) (ω : Ω) :
    D.value (J.noise γ x (back f r t)) s ω =
      Limit.pre D J.layer (.power (α:=α)) γ x (back f r s) ω := by
  rw [Limit.pre_eq _ _ _ _ (back_good f r s) (back_within _ _ (hst.trans_lt ht)) hx]
  let A := J.noise γ x (back f r t)
  let B := J.noise γ x (back f r s)
  have e (M : Measure Point) :
      (∫ q in Laplace.before s, A (ω,q) ∂M) = ∫ q in Laplace.before N, B (ω,q) ∂M := by
    rw [← integral_indicator (Laplace.before_meas s),← integral_indicator (Laplace.before_meas N)]
    apply integral_congr_ae
    filter_upwards with q
    rcases q with ⟨d,y,z⟩
    by_cases h : d ≤ s
    · simp [Laplace.before,A,B,J.noise_eq,back,onTime,indicator,h,h.trans hst,h.trans (hst.trans ht.le)]
    simp [Laplace.before,A,B,J.noise_eq,back,onTime,h,indicator]
  exact congrArg₂ (· - ·) (e (D.N ω)) (e (intensity a))

end Band

def head (μ : FiniteMeasure ℝ) (k : ℕ) (v : Paths.Field Ω)
    (f : Resolve.Probe) (r : ℝ) (t : ℝ≥0) (ω : Ω) :=
  if t = 0 then start μ k f r else read v f r t ω

theorem read_back [F.IsComplete P] (J : Band a k α) (D : MarkedPRM a P F)
    (μ : FiniteMeasure ℝ) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
    (f : Resolve.Probe) (hr : (t:ℝ) < r) (ht : t < N) {s : ℝ≥0} (hst : s ≤ t) :
    let v := stage D J.layer μ (.power (α:=α)) hk hg
    ∀ᵐ ω ∂P, head μ k v f r s ω =
      start μ k f r + D.value (J.noise γ v (back f r t)) s ω := by
  intro v
  have hx := stage_pred D J.layer μ (.power (α:=α)) hk hg
  rcases eq_or_ne s 0 with e|e
  · subst s
    filter_upwards with ω
    rw [J.value_back D hx _ _ _ hst ht]
    simp [head,Limit.pre,finiteNoise,finiteRead,back,onTime]
  have hs := lt_of_le_of_ne bot_le e.symm
  have he := balance D J.layer μ (.power (α:=α)) hk hg f hs
    ((NNReal.coe_le_coe.mpr hst).trans_lt hr)
  filter_upwards [he] with ω eq
  rw [head,ite_eq_right e,J.value_back D hx _ _ _ hst ht]
  exact eq.2

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Band.value_back
#print axioms SHEUnified.L14Increment.read_back
