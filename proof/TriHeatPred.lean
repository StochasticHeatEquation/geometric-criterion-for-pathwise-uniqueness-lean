import TriHeatEvents

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}


open scoped BoundedContinuousFunction
variable {Y : ℕ → Ω → Space}
    {f₀ : Paths.Field (Twice P)} {A B : Twice P → ArrayR}

def ind (C : Set Ω) := C.indicator (fun _ => (1 : ℝ))

def weight (P : Measure Ω) (G : MeasurableSpace Ω) (C : Set Ω) : Ω → ℝ :=
  fun x => max 0 (min 1 (P[ind C | G] x))

theorem weight_mem (P : Measure Ω) (G : MeasurableSpace Ω) (C : Set Ω) (x : Ω) :
    weight (m:=m) P G C x ∈ Icc 0 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem weight_meas (P : Measure Ω) (G : MeasurableSpace Ω) (C : Set Ω) :
    Measurable[G] (weight (m:=m) P G C) :=
  measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)

theorem weight_eq {G : MeasurableSpace Ω} (hg : G ≤ m) {C : Set Ω} (hc : MeasurableSet[m] C) :
    weight (m:=m) P G C =ᵐ[P] P[ind C | G] := by
  have hi : Integrable (ind C) P := (integrable_const (1:ℝ)).indicator hc
  have h : ∀ᵐ x ∂P, ind C x ∈ Icc 0 1 := by
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ C <;> simp [ind,hx]
  have hl := condExp_nonneg (m:=G) (h.mono fun _ hx => hx.1)
  have hu := condExp_mono (m:=G) hi (integrable_const (1:ℝ)) (h.mono fun _ hx => hx.2)
  rw [condExp_const hg] at hu
  filter_upwards [hl,hu] with x hx h'x
  exact (congrArg (max (0:ℝ)) (min_eq_right h'x)).trans (max_eq_right hx)

theorem tilt_eq {G : MeasurableSpace Ω} (hg : G ≤ m)
    {C : Set Ω} (hc : MeasurableSet[m] C) {w Y : Ω → ℝ}
    (hw : w =ᵐ[P] P[ind C | G]) (hy : Measurable[G] Y) (iy : Integrable Y P) :
    (∫ z in C, Y z ∂P) = ∫ z, w z * Y z ∂P := by
  have he : ind C * Y = C.indicator Y := by
    funext z
    by_cases hz : z ∈ C <;> simp [ind,hz]
  have hi : Integrable (ind C) P := (integrable_const (1:ℝ)).indicator hc
  have hj : Integrable (ind C * Y) P := he.symm ▸ iy.indicator hc
  rw [← integral_indicator hc,← he,← integral_condExp (m:=G) hg,
    integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hy.stronglyMeasurable hj hi)]
  exact integral_congr_ae (hw.symm.mul EventuallyEq.rfl)

omit [F.IsRightContinuous] in
theorem tilt_of_all {s : ℝ≥0} {b : Ω → ℝ} (mb : Measurable b)
    (ib : Integrable b P) (eq : ∀ C, MeasurableSet C →
      (∫ x in C, b x ∂P) = ∫ x, weight P (F s) C x * b x ∂P) :
    Measurable[F s] b := by
  have eb : P[b | F s] =ᵐ[P] b := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => integrable_condExp.integrableOn) (fun _ _ _ => ib.integrableOn) ?_
    intro C hc _
    rw [tilt_eq (F.le s) hc (weight_eq (P:=P) (F.le s) hc)
      stronglyMeasurable_condExp.measurable integrable_condExp,eq C hc]
    let w := weight P (F s) C
    have mw := weight_meas P (F s) C
    have iw : Integrable (b * w) P := by
      apply ib.norm.mono' (ib.aestronglyMeasurable.mul
        (mw.mono (F.le s) le_rfl).aestronglyMeasurable)
      refine ae_of_all _ fun x => ?_
      have hx : w x ∈ Icc 0 1 := weight_mem _ _ _ _
      rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg hx.1]
      exact mul_le_of_le_one_right (norm_nonneg _) hx.2
    simpa only [w,Pi.mul_apply,mul_comm] using
      (integral_congr_ae (condExp_mul_of_stronglyMeasurable_right mw.stronglyMeasurable iw ib)).symm.trans
        (integral_condExp (F.le s))
  intro C hc
  exact Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P)
    ((show Measurable[F s] P[b | F s] from stronglyMeasurable_condExp.measurable) hc)
    (eb.symm.mono fun x h => by simp only [mem_preimage,h])

end SHEUnified.TriHeat
end
