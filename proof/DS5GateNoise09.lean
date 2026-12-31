import DS5GateEnergy09
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge
open Unified.Theory10 Unified.Couple.Lip
open Unified.Local16 Unified.Local16.Strong
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (WhiteData WhiteLaw whiteRecord white_meas)
open DotCM DotCM.Canon DotCM.Mix
open DS5.Gauss (rect)
open scoped NNReal ENNReal Unified.Conv Topology RealInnerProductSpace
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3800000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} [G.IsComplete P] [G.IsRightContinuous] {γ ξ : ℝ} {u v : Paths.Field Ω}
    {X Y : Paths.Process Ω} {ρ : Measure WhiteData} {K : Laws WhiteData}
    [IsMarkovKernel K] {f : Reader WhiteData} {g : Ω → State}

open Unified.Gaussian Unified.Mild SHEG14.SignedMild
theorem gap_local (a : Fixed 2) (hγ : 0 ≤ γ) (hl : γ ≤ 1)
    (hu : Paths.PredictableField G.predictable u)
    (hv : Paths.PredictableField G.predictable v)
    (he : ∀ᵐ z ∂P, ∀ n : ℕ, MemLp (slice (diff u v) z) 2 (Clock.spaceTime n)) :
    LocallySquareIntegrable P (gap a γ u v) := by
  intro T
  obtain ⟨n,hn⟩ := exists_nat_ge T
  have le : Clock.spaceTime T ≤ Clock.spaceTime n := by
    unfold Clock.spaceTime
    exact Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right
      (NNReal.coe_le_coe.mpr hn))) le_rfl
  filter_upwards [he] with z hz'
  have hz := (hz' n).mono_measure le
  rw [← Tail.scalar_energy]
  have hm := slice_meas (gap_pred a γ hu hv) z
  have hn : MemLp (slice (gap a γ u v) z) 2 (Clock.spaceTime T) := by
    refine hz.of_le_mul (c:=a.lip γ) hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact amplitude_lip (u:=v) (v:=u) a hγ hl p.1.toNNReal z p.2
  have hf := (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hm.aestronglyMeasurable).mp hn
  rw [Clock.spaceTime,lintegral_prod _ (hm.eNorm.pow_const _).aemeasurable] at hf
  simpa only [Tail.energy,ENNReal.toReal_ofNat,ENNReal.rpow_two,Couple.Lip.slice] using hf.ne

variable {W : WhiteNoise P G} {H : ℝ≥0 → Ω → ℝ → ℝ}

theorem noise_window (h : WhiteInput W H) (w : WhiteInput W (Tail.window 0 1 H))
    {φ : ℝ → ℝ} (hφ : IsTest φ) :
    ∀ᵐ z ∂P, ∀ t ≤ (1 : ℝ≥0), w.noise t (fun p => φ p.2) z =
      h.noise t (fun p => φ p.2) z := by
  obtain ⟨B,hB⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have hp : Good (fun p => φ p.2) :=
    ⟨hφ.1.continuous.measurable.comp measurable_snd,B,fun p => hB _⟩
  have hn (t : ℝ≥0) (ht : t ≤ 1) :
      w.noise t (fun p => φ p.2) =ᵐ[P] h.noise t (fun p => φ p.2) := by
    have hb := good_block 0 t hφ
    have eq : testedCoeff (Tail.window 0 1 H) (block 0 t φ) =
        testedCoeff H (block 0 t φ) := by
      funext s z y
      by_cases hs : s ∈ Ioc (0:ℝ≥0) t
      · simp only [testedCoeff,Tail.window,if_pos (show s ∈ Ioc (0:ℝ≥0) 1 from
          ⟨hs.1,hs.2.trans ht⟩)]
      simp [testedCoeff,block,indicator_of_notMem hs]
    have he : w.noise 1 (block 0 t φ) = h.noise 1 (block 0 t φ) := by
      funext z
      simp only [WhiteInput.noise,dite_eq_left hb]
      congr 1
      exact (show ∀ (a b : ℝ≥0 → Ω → ℝ → ℝ)
        (p : PredictableField G a) (q : PredictableField G b)
        (l : LocallySquareIntegrable P a) (k : LocallySquareIntegrable P b), a = b →
          localIntegral W p l 1 z = localIntegral W q k 1 z from
            by rintro _ _ _ _ _ _ rfl; rfl) _ _ _ _ _ _ eq
    filter_upwards [w.noise_block (s:=0) bot_le ht hφ,h.noise_block (s:=0) bot_le ht hφ]
      with z hz hz'
    rw [he,hz',Pi.sub_apply,Pi.sub_apply,w.noise_initial hp,h.noise_initial hp,
      Pi.zero_apply,sub_zero,sub_zero] at hz
    exact hz.symm
  let T := Iic (1 : ℝ≥0)
  let u := TopologicalSpace.denseSeq T
  filter_upwards [ae_all_iff.mpr fun n => hn (u n).val (u n).property] with z hz t ht
  exact congrFun ((TopologicalSpace.denseRange_denseSeq T).equalizer
    ((w.noise_continuous hp z).comp continuous_subtype_val)
    ((h.noise_continuous hp z).comp continuous_subtype_val) (funext hz)) (⟨t,ht⟩ : T)

#print axioms gap_local
#print axioms noise_window
end DS5.Gate09
