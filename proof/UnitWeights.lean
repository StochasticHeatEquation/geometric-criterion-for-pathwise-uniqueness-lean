import ZoomTransition

/- The only restart estimates used below are expectations at unit terminal
time. The spectral assumptions themselves remain open. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  SHEClosed.Actual SHEClosed.Joint TopologicalSpace
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

local notation "FM" => FiniteMeasure ℝ
variable {K : ℝ≥0 → Kernel FM FM} {Φ : FM → ℝ}
    {D p A T β M ρ k : ℝ}

noncomputable def unitWeight (K : ℝ≥0 → Kernel FM FM) (k ρ D p A : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
    unitQ K k b (powerWeight D p) ν ≤ A * b^ρ * (wide 128 ν + powerWeight D p ν)

noncomputable def fiveWeights (K : ℝ≥0 → Kernel FM FM) (k ρ A : ℝ) : Prop :=
  0 ≤ A ∧ unitWeight K k ρ 128 (1/4) A ∧ unitWeight K k ρ 128 (1/2) A ∧
    unitWeight K k ρ 256 (1/4) A ∧ unitWeight K k ρ 256 (3/4) A ∧
    unitWeight K k ρ 256 (254/1020) A

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

theorem fromUnitWeight (ad : Adapted F X) (ini : ∀ᵐ w ∂P, X 0 w = μ)
    (mean : backwardHeat P F X) (tr : ∀ d, Shift.Transition P F X d (K d))
    (z : zoomKernel K k) (hd : 0 < D) (hp : p ∈ Icc (0:ℝ) 1)
    (est : unitWeight K k ρ D p A) (T : ℝ) :
    powerStep P F X k ρ T D p A := by
  intro u h x hh le tut
  have i := weightObservation ad ini mean hd hp hh k T x
  have hu := hh.trans_le le
  have b := est (h/u) (by positivity) ((div_le_one hu).mpr le)
  exact ⟨i,(zoomConditional ad tr z (weightMeas hd p) hh le tut x i).mono
    fun w hw => hw.trans_le (b _)⟩

theorem fromFiveWeights (ad : Adapted F X) (ini : ∀ᵐ w ∂P, X 0 w = μ)
    (mean : backwardHeat P F X) (tr : ∀ d, Shift.Transition P F X d (K d))
    (z : zoomKernel K k) (est : fiveWeights K k ρ A) (T : ℝ) :
    powerSteps P F X k ρ T A := by
  obtain ⟨ha,a,b,c,d,e⟩ := est
  refine ⟨ha,fromUnitWeight ad ini mean tr z ?_ ?_ a T,
    fromUnitWeight ad ini mean tr z ?_ ?_ b T,fromUnitWeight ad ini mean tr z ?_ ?_ c T,
    fromUnitWeight ad ini mean tr z ?_ ?_ d T,fromUnitWeight ad ini mean tr z ?_ ?_ e T⟩
  all_goals norm_num [mem_Icc]

theorem halfFromEigen (ad : Adapted F X) (ini : ∀ᵐ w ∂P, X 0 w = μ)
    (mean : backwardHeat P F X) (tr : ∀ d, Shift.Transition P F X d (K d))
    (z : zoomKernel K k) (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (eigen : ∀ ν, unitQ K k (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν) (T : ℝ) :
    halfInput P F Φ X k ρ T := by
  intro h x hh ht
  have i := dominatedObservation ad ini mean mf dom (half_pos hh) k T x
  have cp := zoomConditional ad tr z mf (half_pos hh) (half_le_self hh.le)
    (by linarith : h ≤ T) x i
  rw [show (h/2)/h=1/2 by field_simp] at cp
  exact cp.mono fun _ hw => hw.trans (eigen _)

theorem driftFromUnit (ad : Adapted F X) (ini : ∀ᵐ w ∂P, X 0 w = μ)
    (mean : backwardHeat P F X) (tr : ∀ d, Shift.Transition P F X d (K d))
    (z : zoomKernel K k) (ht : 0 < T) (hb : 0 < β) (sb : β < 1)
    (dr : ∀ ν, ¬ hitBox M ν → unitQ K k β (wide 128) ν ≤
      (β*Real.sqrt β)*wide 128 ν) :
    driftInput P F X k T β M := by
  intro x j
  have hu : 0 < T*β^j := by positivity
  have ht' : T*β^j ≤ T := mul_le_of_le_one_right ht.le (pow_le_one₀ hb.le sb.le)
  have e : T*β^(j+1) = T*β^j*β := by rw [pow_succ,mul_assoc]
  have le : T*β^(j+1) ≤ T*β^j := e.trans_le (mul_le_of_le_one_right hu.le sb.le)
  have eq : T*β^(j+1)/(T*β^j) = β := by rw [e,mul_div_cancel_left₀ _ hu.ne']
  have mf : Measurable (wide 128) := weightMeas (by norm_num : (0:ℝ)<128) (1/4)
  have i := dominatedObservation ad ini mean mf (fun ν => ⟨wideNonneg _ _,le_rfl⟩)
    (show 0 < T*β^(j+1) by positivity) k T x
  have cp := zoomConditional ad tr z mf (by positivity) le ht' x i
  rw [eq] at cp
  exact cp.mono fun _ hw h => hw.trans_le (dr _ h)

end CriticalGeometry
