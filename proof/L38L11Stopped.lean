import L38L11Noise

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


/-- Localize by the energy of the uncut integrand. The physical cut is
    retained even when the requested time lies strictly before it. -/
theorem stop_at {A B : ℝ≥0 → Ω → ℝ → ℝ} {σ : Ω → ℝ≥0}
    (W : WhiteNoise P F) (p : PredictableField F A) (l : LocallySquareIntegrable P A)
    (q : PredictableField F B) (k : LocallySquareIntegrable P B)
    (hs : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)))
    (he : B = stopField (fun ω => (σ ω : WithTop ℝ≥0)) A) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, localIntegral W q k t ω = localIntegral W p l (min t (σ ω)) ω := by
  subst B
  let τ := fun ω => (σ ω : WithTop ℝ≥0)
  have hn (n : ℕ) := p.isStoppingTime_energyStop n
  have hm (n : ℕ) := p.memLp_energyStop (P:=P) n
  have hmk (n : ℕ) : MemLp (zeroExtendField (stopField (energyStop A n)
      (stopField τ A))) 2 (volume.prod (P.prod volume)) := by
    have hx : stopField (energyStop A n) (stopField τ A) =
        stopField τ (stopField (energyStop A n) A) := by
      funext s ω y
      simp only [stopField]
      split_ifs <;> rfl
    rw [hx]
    exact stopField_memLp hs (hm n)
  have comm (n : ℕ) :
      integralUpTo W (q.stopField (hn n)) (hmk n) t =
      integralUpTo W ((p.stopField (hn n)).stopField hs) (stopField_memLp hs (hm n)) t := by
    congr 1
    funext s ω y
    simp only [stopField]
    split_ifs <;> rfl
  have hx := (localIntegral_spec W p l).1
  filter_upwards [(l.isLocalizingSequence p).tendsto_top,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W q k (hn n) (hmk n) t,
    ae_all_iff.mpr fun n => integralUpTo_stopped_ae W (p.stopField (hn n)) (hm n) hs
      (hx.2 n) (continuous_stopped_path _ hx.1) t] with ω hw ha hb
  obtain ⟨n,h⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  rw [ha n h.le,comm n,hb n]
  have ht : (↑(min t (σ ω)) : WithTop ℝ≥0) ≤ energyStop A n ω :=
    (WithTop.coe_le_coe.mpr (min_le_left t (σ ω))).trans h.le
  simpa only [stoppedProcess, ← WithTop.coe_min, show ∀ v : ℝ≥0, (v : WithTop ℝ≥0).untopA = v from fun _ => rfl] using
    (stoppedProcess_eq_of_le (u:=localIntegral W p l) (τ:=energyStop A n)
      (ω:=ω) (i:=min t (σ ω)) ht)

omit m in
theorem stop_test (r : Regularization 2) (γ δ : ℝ)
    (T : ℝ≥0) (a : Paths.Field Ω) (n : ℕ) (g : Shape) :
    Gaussian.integrand 1 (RegularizedBounds.clip (cut a T n) (amplitude r.scheme γ a))
      (test T δ g) = stopField (fun ω => (cut a T n ω : WithTop ℝ≥0))
      (Gaussian.integrand 1 (amplitude r.scheme γ a) (test T δ g)) := by
  funext t ω y
  by_cases ht : 0 < t
  · by_cases h : t ≤ cut a T n ω
    · rw [stopField, ite_eq_left (And.intro ht (WithTop.coe_le_coe.mpr h))]
      simp [Gaussian.integrand,RegularizedBounds.clip,h]
    · rw [stopField, ite_eq_right (show ¬(0 < t ∧ (t : WithTop ℝ≥0) ≤ ↑(cut a T n ω)) from fun h' => h (WithTop.coe_le_coe.mp h'.2))]
      simp [Gaussian.integrand,RegularizedBounds.clip,h]
  · simp [Gaussian.integrand,test,Mild.onTime,indicator,stopField,ht]

theorem J_stopped (sol : SchemePath (.white W) r.scheme γ μ X a)
    (h : Profiles K e R δ T f q C) (n j : ℕ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, J sol T δ n f j t ω =
      Real.sqrt 2 * localIntegral W
        (Gaussian.predictable_integrand (root sol).predictable 1 (test_good h j).1)
        ((root sol).testLocal (test_good h j)) (min t (cut a T n ω)) ω := by
  filter_upwards [stop_at W
    (Gaussian.predictable_integrand (root sol).predictable 1 (test_good h j).1)
    ((root sol).testLocal (test_good h j))
    (Gaussian.predictable_integrand (clipped sol T n).predictable 1 (test_good h j).1)
    ((clipped sol T n).testLocal (test_good h j))
    (cut_stop (scheme_data sol).predictable T n)
    (stop_test r γ δ T a n (f j)) t] with ω he
  simp only [J,Shift.WhiteInput.noise,dite_eq_left (test_good h j),he]

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.White
