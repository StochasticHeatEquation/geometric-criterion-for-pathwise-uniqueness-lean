import TriHeatCausal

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

variable {Δ : Type*} [n : MeasurableSpace Δ] [StandardBorelSpace Δ]
    {R : Twice P → Δ} {κ : Kernel Ω (Space × Δ)} [IsMarkovKernel κ]

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem record_visible (R : Twice P → Δ) (F : Filtration ℝ≥0 m) :
    pastFilter (measurable_fst (α:=Space) (β:=Δ)) ≤ recordPast P F R := by
  intro t
  apply (seen_le (Y:=Prod.fst) t).trans
  rw [← MeasurableSpace.comap_comp]
  have h : ∀ t, seen (id : Space → Space) t ≤ pastFilter measurable_id t := fun _ => le_rfl
  exact le_trans (MeasurableSpace.comap_mono (visible h t).comap_le) le_sup_left

def recordGap (Δ : Type*) : Paths.Field (Space × Δ) := display Prod.fst

theorem record_path (Δ : Type*) [MeasurableSpace Δ] :
    path (recordGap Δ) = Prod.fst :=
  path_display (le_refl (pastFilter (measurable_fst (α:=Space) (β:=Δ))))

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem known_gap (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) (R : Twice P → Δ) :
    Paths.PredictableField (recordPast P F R).predictable (recordGap Δ) :=
  display_pred (record_visible R F)

def recordAmp (a γ : ℝ) (u : Paths.Field Ω) (Δ : Type*) : Paths.Field (Ω × Space × Δ) :=
  Triangle.source a γ (Inclusion.field Prod.fst u) (Inclusion.field Prod.snd (recordGap Δ))

def fullHistory (Ω : Type*) [m : MeasurableSpace Ω] := Filtration.const ℝ≥0 m le_rfl

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem split_predict {u : Paths.Field Ω} {v : Paths.Field Δ} {G : Filtration ℝ≥0 n}
    (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField G.predictable v) (a γ : ℝ) :
    Paths.PredictableField (fullHistory (Ω × Δ)).predictable
      (Triangle.source a γ (Inclusion.field Prod.fst u) (Inclusion.field Prod.snd v)) := by
  let H := fullHistory (Ω × Δ)
  have h₁ : ∀ t, @Measurable (Ω × Δ) Ω (H t) (F t) Prod.fst :=
    fun t => measurable_fst.mono le_rfl (F.le t)
  have h₂ : ∀ t, @Measurable (Ω × Δ) Δ (H t) (G t) Prod.snd :=
    fun t => measurable_snd.mono le_rfl (G.le t)
  have pu : Paths.PredictableField H.predictable (Inclusion.field Prod.fst u) :=
    Measurable.comp hu (Couple.pred_prod_lift h₁)
  have pv : Paths.PredictableField H.predictable (Inclusion.field Prod.snd v) :=
    Measurable.comp hv (Couple.pred_prod_lift h₂)
  letI : MeasurableSpace (ℝ≥0 × Ω × Δ) := H.predictable
  exact Group19.amp_meas
    (u:=fun z : (ℝ≥0 × Ω × Δ) × ℝ => u z.1.1 z.1.2.1 z.2)
    (v:=fun z => v z.1.1 z.1.2.2 z.2) pu pv _ _

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem clock_meas (hv : Paths.PredictableField F.predictable v) (a : ℝ) (t : ℝ≥0) :
    Measurable (fun x => ∫⁻ z, Clock.power v a x z ∂Clock.spaceTime t) := by
  let : SigmaFinite (Clock.spaceTime t) := by rw [ClockRoot.strip_eq]; infer_instance
  have h : Measurable (Function.uncurry (Clock.power v a)) := (read_meas hv).pow_const a
  exact h.lintegral_prod_right

theorem clock_sub (v : Paths.Field Ω) (a : ℝ) (x : Ω) {t s : ℝ≥0} (ht : t ≤ s) :
    (∫⁻ z, Clock.power v a x z ∂Clock.spaceTime t) ≤
    ∫⁻ z, Clock.power v a x z ∂Clock.spaceTime s := by
  rw [ClockRoot.strip_eq,ClockRoot.strip_eq]
  apply lintegral_mono' _ le_rfl
  exact Measure.restrict_mono (prod_mono (Ioo_subset_Ioo_right (NNReal.coe_le_coe.mpr ht))
    (subset_refl _)) le_rfl

end SHEUnified.TriHeat
end
