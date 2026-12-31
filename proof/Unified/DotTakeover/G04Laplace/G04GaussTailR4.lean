import Unified.DotTakeover.G04Laplace.G04StableTailR2
import Unified.RegularWhiteStop
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
namespace SHEClosed.Actual

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {W : WhiteNoise P F} {γ : ℝ} {r T : ℝ≥0}

/-- Reuse the exact original local Walsh integral with a deterministic
prefix; no independent noise version is introduced. -/
theorem local_walsh_prefix_end {G : ℝ≥0 → Ω → ℝ → ℝ} (W : WhiteNoise P F)
    (p : PredictableField F G) (f : LocallySquareIntegrable P G)
    (hz : ∀ s ω y, r < s → G s ω y = 0) (T : ℝ≥0) :
    localIntegral W p f T =ᵐ[P] localIntegral W p f (min r T) := by
  have h (n : ℕ) := p.isStoppingTime_energyStop n
  have g (n : ℕ) := p.memLp_energyStop (P := P) n
  filter_upwards [(f.isLocalizingSequence p).tendsto_top,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W p f (h n) (g n) T,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W p f (h n) (g n) (min r T)]
    with ω hw ht hu
  obtain ⟨n,hn⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
  have he : integralUpTo W (p.stopField (h n)) (g n) T =
      integralUpTo W (p.stopField (h n)) (g n) (min r T) := by
    unfold integralUpTo
    congr 1
    funext s ω y
    by_cases hs : s ≤ r
    · simp [timeWindow,le_min_iff,hs]
    · simp only [timeWindow,stopField,hz s ω y (lt_of_not_ge hs)]
      split_ifs <;> rfl
  rw [ht n hn.le,hu n ((WithTop.coe_le_coe.mpr (min_le_right r T)).trans hn.le),he]

/-- The actual Gaussian terminal profile minus the heat evolution of X_r
is controlled by its original noise tail. -/
theorem gaussian_terminal_tail_l1 (h : Gaussian.WeakSolution W γ μ X u)
    (hrT : r < T) (x : ℝ)
    (hf : (∫⁻ ω, Tail.clock 2 r T (probe u γ T x T) ω ∂P) ≠ ∞) :
    (∫⁻ ω, ‖(profile X (bot_le.trans_lt hrT) x ω:ℝ)-back X T x r ω‖ₑ ∂P) ≤
      whiteC 1 * (∫⁻ ω, Tail.clock 2 r T (probe u γ T x T) ω ∂P)^(1/2:ℝ) := by
  have ht : 0 < T := bot_le.trans_lt hrT
  obtain ⟨I,j,p,i,hI⟩ := gaussian_trace h ht x
  let G := probe u γ T x T
  let J := stopField (fun _ : Ω => (r:WithTop ℝ≥0)) G
  let τ : Ω → WithTop ℝ≥0 := fun _ => r
  have hτ : IsStoppingTime F τ := isStoppingTime_const F r
  have jp : PredictableField F J := p.stopField hτ
  have ji : LocallySquareIntegrable P J := Unified.Regular.white_stop_local i τ
  have hJval (s : ℝ≥0) (ω : Ω) (y : ℝ) : J s ω y =
      if s ∈ Ioc 0 r then G s ω y else 0 := by
    unfold J stopField
    apply if_congr
    · exact ⟨fun h => ⟨h.1,WithTop.coe_le_coe.mp h.2⟩,fun h => ⟨h.1,WithTop.coe_le_coe.mpr h.2⟩⟩
    · rfl
    · rfl
  have hfull := terminal_clock h.paths (by norm_num) le_rfl h.admissible.1 h.admissible.2
    (whiteC_ne _) (weak_gaussian_mass h) (weak_gaussian_strips h le_rfl) ht x
  have hprefix : (∫⁻ ω, Tail.clock 2 0 T J ω ∂P) ≠ ∞ := by
    apply ne_top_of_le_ne_top hfull
    apply lintegral_mono
    intro ω
    unfold Tail.clock
    apply lintegral_mono
    intro s
    apply lintegral_mono
    intro y
    change ‖J s.toNNReal ω y‖ₑ ^ (2:ℝ) ≤ ‖G s.toNNReal ω y‖ₑ ^ (2:ℝ)
    rw [hJval]
    split_ifs <;> simp
  have hl := white_local W p jp i ji hτ (by intro s ω y hs hsr; exact
    (ite_eq_left ⟨hs,hsr⟩).symm) r
  have hz : ∀ s ω y, r < s → J s ω y = 0 := by
    intro s ω y hs
    rw [hJval,ite_eq_right (fun h => hs.not_ge h.2)]
  have hJ := local_walsh_prefix_end W jp ji hz T
  have hp : Tail.Pred F G := p
  have ha := (ae_lt_top (hp.clock 2 r T) hf).mono fun _ hw => hw.ne
  obtain ⟨ι,hι,⟨b⟩⟩ := Tail.basis_exists ℝ
  let := hι.to_subtype
  obtain ⟨M,k⟩ := Tail.walsh_exists b W hp ha
  have hs := k.scalarize 1
  have heq : (fun s ω y => inner ℝ (1:ℝ) (Tail.window r T G s ω y)) = G-J := by
    funext s ω y
    rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,hJval]
    by_cases h₁ : r < s
    · by_cases h₂ : s ≤ T
      · have h₀ : 0 < s := bot_le.trans_lt h₁
        simp [Tail.window,G,mem_Ioc,probe,Gaussian.integrand,onTime,h₁,h₂,h₀,not_le.mpr h₁]
      · have h₃ : ¬ s ≤ r := not_le.mpr h₁
        simp [Tail.window,G,mem_Ioc,probe,Gaussian.integrand,onTime,h₁,h₂,h₃]
    · by_cases h₀ : 0 < s
      · simp [Tail.window,G,mem_Ioc,probe,Gaussian.integrand,onTime,h₁,le_of_not_gt h₁,h₀]
      · simp [Tail.window,G,mem_Ioc,probe,Gaussian.integrand,onTime,h₁,h₀]
  rw [heq] at hs
  obtain ⟨hd,hk,hs⟩ := hs
  have hsub := Regularity.subtract W p i hfull jp ji hprefix hd hk
  have he : ∀ᵐ ω ∂P, ‖(profile X ht x ω:ℝ)-back X T x r ω‖ₑ ≤ Tail.maximum r T M ω := by
    filter_upwards [j.profile_ae ht,j.heat r hrT,hI,hl,hJ,hsub,hs,k.zero] with ω h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    rw [h₁,h₂,endpoint,add_sub_add_left_eq_sub,h₃ T,h₃ r,h₄ (WithTop.coe_le_coe.mpr le_rfl)]
    rw [min_eq_left hrT.le] at h₅
    rw [← h₅,← mul_sub,h₆]
    have hh : M T ω = Real.sqrt 2 * localIntegral W hd hk T ω := by
      simpa only [Real.inner_apply,mul_one,one_mul] using h₇ T
    rw [← hh]
    refine le_iSup₂_of_le (T:ℝ) ⟨by exact_mod_cast hrT.le,le_rfl⟩ ?_
    simp [h₈ r le_rfl]
  have hb := k.gaussian_maximal_clock (G:=univ) MeasurableSet.univ (q:=1) le_rfl
  simp only [Measure.restrict_univ,ENNReal.rpow_one] at hb
  refine ((lintegral_mono_ae he).trans hb).trans ?_
  exact mul_le_mul_of_nonneg_left (prob_power (by norm_num : 0 < (1/2:ℝ))
    (by norm_num) (hp.clock 2 r T)) bot_le

end SHEClosed.Actual
#print axioms SHEClosed.Actual.local_walsh_prefix_end
#print axioms SHEClosed.Actual.gaussian_terminal_tail_l1
