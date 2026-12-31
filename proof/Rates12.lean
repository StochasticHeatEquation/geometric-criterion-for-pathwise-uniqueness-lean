import Energy12
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

open ProbabilityTheory
namespace Physical
variable {Ω : Type} [MeasurableSpace Ω]

def powerRate (ρ : ℝ × Ω → ℝ → ℝ) (j : ℝ) (t : ℝ) (o : Ω) :=
  ∫ y, (ρ (t,o) y)^j
def squareRate (ρ : ℝ × Ω → ℝ → ℝ) (t : ℝ) (o : Ω) :=
  ∫ y, (ρ (t,o) y)^2

theorem stop_meas (D : PathData Ω) (i : ℕ) : Measurable (stop D i) := by
  let W : Window Ω :=
    ⟨fun _ => 0,fun _ => 1,fun _ => 0,D.T,D.hT,D.Z,D.mass,D.Aj,D.A₂,
      fun _ _ => ⟨0,Measure.dirac 0,le_rfl,by infer_instance⟩⟩
  exact clock_measurable W i (fun q => D.mz q) (fun q => D.mm q) (fun q => D.mj q) (fun q => D.m₂ q)
    (fun u t ht => alarm_right i _ _ _ _ t (D.rz u t ht)
      (D.rm u t ht) (D.rj u t ht) (D.r₂ u t ht))

structure EnergyLaw (D : PathData Ω) (ρ : ℝ × Ω → ℝ → ℝ) (j : ℝ) (o : Ω) : Prop where
  ij : Integrable (fun t => powerRate ρ j t o) (clockVol D.T)
  isq : Integrable (fun t => squareRate ρ t o) (clockVol D.T)
  pos : ∀ᵐ t ∂clockVol D.T, ∀ y, 0 ≤ ρ (t,o) y
  ej : ∀ t ∈ Icc 0 D.T, D.Aj o t = ∫ s in Ioc 0 t, powerRate ρ j s o
  esq : ∀ t ∈ Icc 0 D.T, D.A₂ o t = ∫ s in Ioc 0 t, squareRate ρ s o

theorem stopped_rates (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : PathData Ω) (ρ : ℝ × Ω → ℝ → ℝ) (j : ℝ) (i : ℕ)
    (mr : Measurable (Function.uncurry ρ))
    (law : ∀ᵐ o ∂μ, EnergyLaw D ρ j o) :
    Integrable (Function.uncurry (gate (stop D i) (powerRate ρ j))) (ST μ D.T) ∧
    Integrable (Function.uncurry (gate (stop D i) (squareRate ρ))) (ST μ D.T) := by
  have mj : Measurable (Function.uncurry (powerRate ρ j)) :=
    ((mr.pow (measurable_const (a := j))).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
  have ms : Measurable (Function.uncurry (squareRate ρ)) :=
    ((mr.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have bounds (o : Ω) : stop D i o ∈ Icc 0 D.T := clock_bounds D.hT _ _ _ _ i
  have upper (o : Ω) (s : ℝ) (hs : s ∈ Ico 0 (stop D i o)) :
      D.Aj o s ≤ (i:ℝ)+1 ∧ D.A₂ o s ≤ (i:ℝ)+1 :=
    max_le_iff.mp (max_le_iff.mp (pre_clock D.hT (D.Z o) (D.mass o)
      (D.Aj o) (D.A₂ o) i hs.1 hs.2).2).2
  constructor
  · apply stop_energy μ D.T ((i:ℝ)+1) _ _ (stop_meas D i) mj (by positivity)
    filter_upwards [law] with o h
    refine ⟨bounds o,h.ij,?_⟩
    intro s hs
    have le := hs.2.le.trans (bounds o).2
    have u := (upper o s hs).1
    rw [h.ej s ⟨hs.1,le⟩] at u
    refine Eq.trans_le (integral_congr_ae ?_) u
    have hp := h.pos.filter_mono (ae_mono (Measure.restrict_mono_set volume
      (show Ioc 0 s ⊆ Ioc 0 D.T from fun t ht => ⟨ht.1,ht.2.trans le⟩)))
    filter_upwards [hp] with t ht
    exact abs_of_nonneg (integral_nonneg (fun y => Real.rpow_nonneg (ht y) _))
  · apply stop_energy μ D.T ((i:ℝ)+1) _ _ (stop_meas D i) ms (by positivity)
    filter_upwards [law] with o h
    refine ⟨bounds o,h.isq,?_⟩
    intro s hs
    have u := (upper o s hs).2
    rw [h.esq s ⟨hs.1,hs.2.le.trans (bounds o).2⟩] at u
    refine Eq.trans_le (integral_congr_ae ?_) u
    exact Eventually.of_forall (fun t => abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _)))
#print axioms stopped_rates
end Physical
end Gen.Par
