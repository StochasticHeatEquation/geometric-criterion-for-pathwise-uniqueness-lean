import L14Increment.ClockL1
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

open Local17.Physical L14Amplitude
variable {E : Type*} [MeasurableSpace E] {m0 : Measure E}
    {φ : ℕ → ℕ} {v w : ℕ → E → ℝ≥0} {X U : E → ℝ≥0}

theorem energy_copy {V : ℕ → E → ℝ≥0} {L : E → ℝ≥0}
    (h : Energy m0 v U) (mv : ∀ n, Measurable (V n)) (mL : Measurable L)
    (ev : ∀ n, v n =ᵐ[m0] V n) (eu : U =ᵐ[m0] L) : Energy m0 V L := by
  obtain ⟨_,_,iv,iU,p,q⟩ := h
  have eq (n) : (fun z => mass (v n z)) =ᵐ[m0] (fun z => mass (V n z)) :=
    (ev n).mono fun z e => congrArg mass e
  have ec : (fun z => mass (U z)) =ᵐ[m0] (fun z => mass (L z)) :=
    eu.mono fun z e => congrArg mass e
  refine ⟨mv,mL,fun n => (iv n).congr (eq n),iU.congr ec,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr ev,eu,p] with z e f h
    rw [← f]
    exact h.congr' (Eventually.of_forall fun n => congrArg NNReal.toReal (e n))
  rw [← integral_congr_ae ec]
  exact q.congr' (Eventually.of_forall fun n => integral_congr_ae (eq n))

def fill {Y : Type*} (φ : ℕ → ℕ) (v : ℕ → Y) (U : Y) := Function.extend φ v (fun _ => U)

theorem fill_at {Y : Type*} (hφ : StrictMono φ) (v : ℕ → Y) (U : Y) (n : ℕ) :
    fill φ v U (φ n) = v n := hφ.injective.extend_apply _ _ _

theorem fill_tendsto {Y : Type*} {v : ℕ → Y} {U : Y} {g : Y → ℝ} (hφ : StrictMono φ)
    (h : Tendsto (fun n => g (v n)) atTop (𝓝 (g U))) :
    Tendsto (fun n => g (fill φ v U n)) atTop (𝓝 (g U)) := by
  apply tendsto_def.mpr
  intro S hs
  obtain ⟨n,hn⟩ := eventually_atTop.1 (h.eventually hs)
  refine eventually_atTop.2 ⟨φ n, fun k hk => ?_⟩
  change g (fill φ v U k) ∈ S
  by_cases he : ∃ j, φ j = k
  · obtain ⟨j,rfl⟩ := he
    rw [fill_at hφ]
    exact hn j (hφ.le_iff_le.mp hk)
  rw [fill,Function.extend_apply' _ _ _ he]
  exact mem_of_mem_nhds hs

theorem energy_fill (hφ : StrictMono φ) (h : Energy m0 v U) :
    Energy m0 (fill φ v U) U := by
  obtain ⟨mv,mu,iv,iu,p,q⟩ := h
  have prop (n) : Measurable (fill φ v U n) ∧ Integrable (fun z => mass (fill φ v U n z)) m0 := by
    by_cases he : ∃ j, φ j = n
    · obtain ⟨j,rfl⟩ := he
      rw [fill_at hφ]
      exact ⟨mv j,iv j⟩
    rw [fill,Function.extend_apply' _ _ _ he]
    exact ⟨mu,iu⟩
  exact ⟨fun n => (prop n).1,mu,fun n => (prop n).2,iu,p.mono (fun z hz =>
    fill_tendsto (g:=fun w : E → ℝ≥0 => (w z:ℝ)) hφ hz),
    fill_tendsto (g:=fun w : E → ℝ≥0 => ∫ z, mass (w z) ∂m0) hφ q⟩

theorem clock_subseq (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    {c y : E → ℝ} {C : ℝ} (hφ : StrictMono φ) (hw : Energy m0 w X) (hv : Energy m0 v U)
    (l : ∀ n, ∀ᵐ z ∂m0, v n z ≤ w n z)
    (mc : Measurable c) (hc : ∀ z, c z ∈ Icc 0 C) (pC : 0 ≤ C) (my : Measurable y) :
    Tendsto (fun n => ∫ z, |clock i γ (φ n) (c z) (y z) (w n z) (v n z) -
        (c z)^orderedAlpha i * ((X z:ℝ)^(orderedAlpha i*γ) - (U z:ℝ)^(orderedAlpha i*γ))| ∂m0)
      atTop (𝓝 0) := by
  let V n z := min (v n z) (w n z)
  let L z := min (U z) (X z)
  have ev (n) : v n =ᵐ[m0] V n := (l n).mono fun z e => (min_eq_left e).symm
  have eu : U =ᵐ[m0] L := by
    filter_upwards [hw.2.2.2.2.1,hv.2.2.2.2.1,ae_all_iff.mpr l] with z a b e
    exact (min_eq_left (NNReal.coe_le_coe.mp (le_of_tendsto_of_tendsto b a
      (Eventually.of_forall fun n => NNReal.coe_le_coe.mpr (e n))))).symm
  have hV : Energy m0 V L := energy_copy hv (fun n => (hv.1 n).min (hw.1 n)) (hv.2.1.min hw.2.1) ev eu
  have le (n z) : fill φ V L n z ≤ fill φ w X n z := by
    by_cases he : ∃ j, φ j = n
    · obtain ⟨j,rfl⟩ := he
      rw [fill_at hφ,fill_at hφ]
      exact min_le_right ..
    rw [fill,fill,Function.extend_apply' _ _ _ he,Function.extend_apply' _ _ _ he]
    exact min_le_right ..
  have t := clock_L1 i hg (energy_fill hφ hw) (energy_fill hφ hV) le mc hc pC my
  refine (t.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,fill_at hφ]
  apply integral_congr_ae
  filter_upwards [ev n,eu] with z e h
  rw [e,h]

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.energy_copy
#print axioms SHEUnified.L14Increment.energy_fill
#print axioms SHEUnified.L14Increment.clock_subseq
