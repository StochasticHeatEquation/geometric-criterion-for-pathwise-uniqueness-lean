import Actual.ProbeSub
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild Unified.Translation SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual.Regularity
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {T : ℝ≥0} {γ a t q H : ℝ} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}

theorem gaussian_moment (h : Gaussian.WeakSolution W γ μ X u) (ht : 0 < T) (hq : 1 ≤ q)
    {x z : ℝ} (hf : ∀ᵐ ω ∂P, incrementClock u 2 γ T x z ω ≠ ∞) :
    eLpNorm (fun ω => noisePart μ X ht x ω - noisePart μ X ht z ω) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal ((whiteC q)^(1/q:ℝ)).toReal *
        (∫⁻ ω, incrementClock u 2 γ T x z ω ^ (q/2) ∂P) ^ (1/q:ℝ) := by
  have hg : 0 < γ := by linarith [h.admissible.1]
  have hp := delta_pred h.paths.predictable γ T x z
  have hc := delta_clock h.paths (by norm_num) hg x z T
  rw [← hc] at hf ⊢
  obtain ⟨ι,hι,⟨b⟩⟩ := Tail.basis_exists ℝ
  let := hι.to_subtype
  obtain ⟨M,j⟩ := Tail.walsh_exists b W hp hf
  apply terminal_moment (zero_lt_one.trans_le hq) hp hf j.1 (fun ω => (j.2.1 ω).isCadlag)
    (white_windows j hq) ((noise_meas h.paths.adapted ht x).sub (noise_meas h.paths.adapted ht z))
  have hs := j.scalarize 1
  rw [delta_window] at hs
  obtain ⟨hd,hk,hs⟩ := hs
  obtain ⟨_,p,i,ex⟩ := (gaussian_terminal h ht).2 x
  obtain ⟨_,p',i',ez⟩ := (gaussian_terminal h ht).2 z
  have he (y : ℝ) := terminal_clock h.paths (by norm_num) le_rfl h.admissible.1 h.admissible.2
    (whiteC_ne _) (weak_gaussian_mass h) (weak_gaussian_strips h le_rfl) ht y
  filter_upwards [ex,ez,subtract W p i (he x) p' i' (he z) hd hk,hs,j.zero] with ω hx hz hd' hj h0
  have hj' : M T ω = Real.sqrt 2 * localIntegral W hd hk T ω := by
    simpa only [Real.inner_apply,mul_one,one_mul] using hj T
  rw [h0 0 le_rfl,sub_zero,hj']
  erw [← hd']
  simp only [Pi.sub_apply,noisePart,hx,hz]
  ring

theorem stable_moment (h : Stable.LocalWeakSolution D γ μ X u) (ht : 0 < T) (hq : 1 ≤ q)
    (hlt : q < α.val) {x z : ℝ} (hf : ∀ᵐ ω ∂P, incrementClock u α.val γ T x z ω ≠ ∞) :
    eLpNorm (fun ω => noisePart μ X ht x ω - noisePart μ X ht z ω) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal ((jumpC α q)^(1/q:ℝ)).toReal *
        (∫⁻ ω, incrementClock u α.val γ T x z ω ^ (q/α.val) ∂P) ^ (1/q:ℝ) := by
  have ha := zero_lt_one.trans α.property.1
  have hg : 0 < γ := lt_of_lt_of_le (by positivity) h.admissible.1
  have hp := delta_pred h.paths.predictable γ T x z
  have hc := delta_clock h.paths ha hg x z T
  rw [← hc] at hf ⊢
  obtain ⟨ι,hι,⟨b⟩⟩ := Tail.basis_exists ℝ
  let := hι.to_subtype
  obtain ⟨M,j⟩ := Tail.jump_exists b D hp MeasurableSet.univ hf
  apply terminal_moment (zero_lt_one.trans_le hq) hp hf j.1 j.2.1
    (jump_windows j hp MeasurableSet.univ hq hlt)
    ((noise_meas h.paths.adapted ht x).sub (noise_meas h.paths.adapted ht z))
  have hs := j.scalarize hp MeasurableSet.univ hf 1
  rw [delta_mark] at hs
  obtain ⟨_,I,hi,ex⟩ := (stable_terminal h ht).2 x
  obtain ⟨_,J,hj,ez⟩ := (stable_terminal h ht).2 z
  filter_upwards [ex,ez,(hi.sub hj).unique hs,j.zero] with ω hx hz hd h0
  have he := hd T
  simp only [Real.inner_apply,one_mul] at he
  rw [h0 0 le_rfl,sub_zero,← he]
  simp [noisePart,hx,hz]

end SHEClosed.Actual.Regularity
