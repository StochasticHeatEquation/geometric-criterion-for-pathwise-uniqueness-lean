import Unified.MildMesh
import Unified.MildDrift
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Mild
open Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {X : Paths.Process Ω}
variable {φ ψ : Family} {C : ℝ} {J : Test → Ω → ℝ} {a b c : ℝ≥0}

/-- Freeze the spatial test on each interval, using the right endpoint
measure for the change of test. Both limits are pathwise except for the
scalar stochastic integral, for which convergence in probability suffices. -/
theorem Operator.dynamic (op : Operator P X T J) (h : Regular T φ ψ C)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IntegrableOn (rate (fun t => X t ω) φ ψ) (Ioc (0:ℝ) T) volume ∧
      pair (X T ω) (φ T) = pair (X 0 ω) (φ 0) +
        (∫ s in Ioc (0:ℝ) T, rate (fun t => X t ω) φ ψ s) + J (onTime T φ) ω := by
  let δ := fun n : ℕ => ((T:ℝ) - ((0:ℝ≥0):ℝ)) * (1/2:ℝ)^n
  have hd : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_const_nhds (x := (T:ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  choose f hf ho he hw using fun n => op.mesh h n (show (0:ℝ≥0) ≤ T from bot_le) le_rfl
  have hb (n : ℕ) (z : ℝ≥0 × ℝ) : ‖f n z‖ ≤ C := by
    by_cases hz : z.1 ∈ Ioc 0 T
    · obtain ⟨l,_,hl,_,hx⟩ := he n z hz
      rw [hx]
      exact (h.bound _ (time_mem (hl.trans hz.2)) _).1
    · rw [ho n z hz,norm_zero]
      exact h.pos
  have hl (z : ℝ≥0 × ℝ) : Tendsto (fun n => f n z) atTop (𝓝 (onTime T φ z)) := by
    by_cases hz : z.1 ∈ Ioc 0 T
    · choose l _ hle hδ hx using fun n => he n z hz
      have ht : Tendsto (fun n => (l n : ℝ)) atTop (𝓝 (z.1:ℝ)) := by
        have hd' := (tendsto_const_nhds (x := (z.1:ℝ))).sub hd
        rw [sub_zero] at hd'
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hd' tendsto_const_nhds
          (fun n => sub_le_comm.mp (hδ n)) (fun n => hle n)
      rw [onTime,indicator_of_mem hz]
      simp_rw [hx]
      exact (h.time _ (time_mem hz.2) z.2).continuousAt.tendsto.comp ht
    · simp only [fun n => ho n z hz,onTime,indicator_of_notMem hz]
      exact tendsto_const_nhds
  have hg : Good (onTime T φ) := ⟨measurable_of_tendsto_metrizable (fun n => (hf n).1)
    (tendsto_pi_nhds.mpr hl),C,fun z => le_of_tendsto' (hl z).norm (fun n => hb n z)⟩
  obtain ⟨k,hk,hj⟩ := (op.limit (fun n => (hf n).1) hb hg hl).exists_seq_tendsto_ae
  filter_upwards [hc,hj,ae_all_iff.mpr hw] with ω hy hω ha
  choose d hi eq hr using ha
  have reads (n) : Reads T φ ψ (fun t => X t ω) (δ n) (d n) := by
    intro s hs
    obtain ⟨l,r,_,hrt,h1,h2,h3,h4⟩ := hr n s (by simpa using hs)
    have hlr : l ≤ r := NNReal.coe_le_coe.mp (h1.trans h2)
    exact ⟨l,r,hlr.trans hrt,hrt,h1,h2,h3,h4⟩
  have hi' (n) : IntegrableOn (d n) (Ioc (0:ℝ) T) volume := by simpa using hi n
  obtain ⟨hit,ht⟩ := drift_limit h hy hd hi' reads
  refine ⟨hit,?_⟩
  have ht' := ((tendsto_const_nhds (x := pair (X 0 ω) (φ 0))).add
    (ht.comp hk.tendsto_atTop)).add hω
  refine tendsto_nhds_unique (tendsto_const_nhds (f := (atTop : Filter ℕ))) ?_
  apply ht'.congr'
  filter_upwards with n
  simpa [Function.comp_def] using (eq (k n)).symm

end Unified.Mild
