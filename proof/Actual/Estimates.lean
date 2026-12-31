import Bare.Replay
open MeasureTheory Set SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted
open scoped NNReal ENNReal
noncomputable section
namespace SHEClosed.Actual

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {γ q a p : ℝ} {K : ℝ≥0∞}

/-- The original kernel and time axis, including the singular terminal cut. -/
def A (u : Paths.Field Ω) (a γ x : ℝ) (ω : Ω) :=
  ∫⁻ z, raw a (a*γ) 1 x (field u ω) z ∂boxMeasure 1

theorem unit_moment (path : Paths.WeakData P F a μ X u)
    (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hp : 1 ≤ p) (hk : K ≠ ⊤) (hi : LMass P (field u) (a*γ))
    (strips : Strips P u μ a γ p K) (x : ℝ) :
    (∫⁻ ω, A u a γ x ω ^ p ∂P) ≤ boundC a (a*γ) p K *
      (1 + ENNReal.ofReal (HeatStart.evolve μ 1 x) ^ (a*γ*p)) := by
  have ha0 := zero_lt_one.trans ha
  have hg0 : 0 < γ := lt_of_lt_of_le (by positivity) hg
  have hu := field_measurable F path.predictable
  have hm : ScaledMild P (field u) μ a γ p K := fun r hr y =>
    local_of_strips (by positivity) (scaled_measurable _ _ hu) (strips r hr y)
  have hA (ω : Ω) : A u a γ x ω = scaleClock a γ 1 x (field u ω) := by
    have hω : Measurable (field u ω) := hu.comp ((measurable_const (a:=ω)).prodMk measurable_id)
    unfold A scaleClock
    rw [scale_clock ha hg0 hg' zero_lt_one x hω]
    simp
  simp_rw [hA]
  simpa using scaled_moment ha ha' hg hg' hp hk hu hi hm zero_lt_one x

variable [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem gaussian_weighted (h : Gaussian.WeakSolution W γ μ X u) (hq : 2 ≤ q) (x : ℝ) :
    (∫⁻ ω, A u 2 γ x ω ^ (q/2) ∂P) ≤ boundC 2 (2*γ) (q/2) (whiteC (2*γ*(q/2))) *
      (1 + ENNReal.ofReal (HeatStart.evolve μ 1 x) ^ (γ*q)) := by
  have hp : 1 ≤ q/2 := by linarith
  rw [show γ*q = 2*γ*(q/2) by ring]
  exact unit_moment h.paths (by norm_num) le_rfl h.admissible.1 h.admissible.2 hp (whiteC_ne _)
    (weak_gaussian_mass h) (weak_gaussian_strips h hp) x

theorem stable_weighted (h : Stable.LocalWeakSolution D γ μ X u) (x : ℝ) :
    (∫⁻ ω, A u α.val γ x ω ∂P) ≤ boundC α.val (α.val*γ) 1 (jumpC α (α.val*γ*1)) *
      (1 + ENNReal.ofReal (HeatStart.evolve μ 1 x) ^ (α.val*γ)) := by
  simpa using unit_moment h.paths α.property.1 α.property.2.le h.admissible.1 h.admissible.2
    le_rfl (jumpC_ne _ _) (weak_stable_mass h) (weak_stable_strips h) x

def whiteBound (γ q : ℝ) :=
  coefficient 2 γ (max 1 (q/2)) q (whiteC q) (whiteC (2*γ*max 1 (q/2)))
def jumpBound (α : Stable.Index) (γ q : ℝ) :=
  coefficient α.val γ 1 q (jumpC α q) (jumpC α (α.val*γ*1))

theorem gaussian_smoothed (h : Gaussian.WeakSolution W γ μ X u) (hq : 1 ≤ q) (T : ℝ≥0) :
    ∃ J, Operator P X T J ∧ SmoothedBound P μ J T (scaling 2 γ) γ q (whiteBound γ q) := by
  obtain ⟨J,op,win⟩ := weak_gaussian_heat h hq T
  have hp : 1 ≤ max 1 (q/2) := le_max_left _ _
  exact ⟨J,op,weak_smoothed_of_strips h.paths op (by norm_num) le_rfl h.admissible.1
    h.admissible.2 hp (zero_lt_one.trans_le hq) (by linarith [le_max_right (1:ℝ) (q/2)])
    (whiteC_ne _) (whiteC_ne _) (weak_gaussian_mass h) (weak_gaussian_strips h hp) win⟩

theorem stable_smoothed (h : Stable.LocalWeakSolution D γ μ X u) (hq : 1 ≤ q)
    (hlt : q < α.val) (T : ℝ≥0) :
    ∃ J, Operator P X T J ∧ SmoothedBound P μ J T (scaling α.val γ) γ q (jumpBound α γ q) := by
  obtain ⟨J,op,win⟩ := weak_stable_heat h hq hlt T
  exact ⟨J,op,weak_smoothed_of_strips h.paths op α.property.1 α.property.2.le h.admissible.1
    h.admissible.2 le_rfl (zero_lt_one.trans_le hq) (by simpa using hlt.le)
    (jumpC_ne _ _) (jumpC_ne _ _) (weak_stable_mass h) (weak_stable_strips h) win⟩

variable {T : ℝ≥0} {v : Ω → ℝ → ℝ≥0}

theorem gaussian_centered (h : Gaussian.WeakSolution W γ μ X u) (hq : 1 ≤ q) (ht : 0 < T)
    (hv : ∀ x, Measurable fun ω => v ω x)
    (hd : ∀ᵐ ω ∂P, Continuous (v ω) ∧ (X T ω : Measure ℝ) = Paths.densityMeasure (v ω)) (x : ℝ) :
    eLpNorm (fun ω => (v ω x : ℝ) - HeatStart.evolve μ T x) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (whiteBound γ q *
        ((T:ℝ)^scaling 2 γ + (T:ℝ)^(scaling 2 γ*(1-γ))*HeatStart.evolve μ T x^γ)) := by
  obtain ⟨J,op,hb⟩ := gaussian_smoothed h hq T
  exact centered_density op ht h.paths.cadlag h.paths.initial h.paths.adapted.measurable v hv hd
    (le_trans (by norm_num) h.admissible.1) hb x

theorem stable_centered (h : Stable.LocalWeakSolution D γ μ X u) (hq : 1 ≤ q) (hlt : q < α.val)
    (ht : 0 < T) (hv : ∀ x, Measurable fun ω => v ω x)
    (hd : ∀ᵐ ω ∂P, Continuous (v ω) ∧ (X T ω : Measure ℝ) = Paths.densityMeasure (v ω)) (x : ℝ) :
    eLpNorm (fun ω => (v ω x : ℝ) - HeatStart.evolve μ T x) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (jumpBound α γ q *
        ((T:ℝ)^scaling α.val γ + (T:ℝ)^(scaling α.val γ*(1-γ))*HeatStart.evolve μ T x^γ)) := by
  obtain ⟨J,op,hb⟩ := stable_smoothed h hq hlt T
  exact centered_density op ht h.paths.cadlag h.paths.initial h.paths.adapted.measurable v hv hd
    ((div_nonneg zero_le_one (zero_le_one.trans α.property.1.le)).trans h.admissible.1) hb x
end SHEClosed.Actual
