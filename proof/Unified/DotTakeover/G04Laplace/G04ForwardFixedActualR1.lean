import Unified.DotTakeover.G04Laplace.G04GridForwardPointR4
import Unified.DotTakeover.G04Laplace.G04ReflectedMomentR2
import Unified.DotTakeover.G04Laplace.G04DualFixedActualR1
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
namespace G04.Dual.Grid

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {V : Paths.Process E} {σ η : E → WithTop ℝ≥0} {R T r : ℝ≥0} {B : Set Ω}
    {α j q K L h γ ε C : ℝ} {b : Branch} {f₀ : ℝ → ℝ} {J : E → List Hit}
    {μ : Iterate.Space} {ν₀ : FiniteMeasure ℝ} [G.IsRightContinuous]

theorem gridForward_fixedLag_read_limit (hX : Adapted F X) (hcX : ∀ᵐ ω ∂P, IsCadlag (fun a => X a ω))
    (hu : Paths.PredictableField F.predictable u) (hV : Adapted G V)
    (hcV : ∀ᵐ ζ ∂Q, IsCadlag (fun a => V a ζ)) (hs : IsStoppingTime G σ)
    (hpre : ∀ᵐ ζ ∂Q, ∀ s ∈ Ioc (0:ℝ) (endTime T σ ζ:ℝ), pre V ζ s ≤ L)
    (hcap : ∀ᵐ ζ ∂Q, ∀ t : ℝ≥0, (t:WithTop ℝ≥0) < σ ζ → t ≤ T → mass (V t ζ) ≤ L)
    (hT : 0 < T) (hTR : T ≤ R) (hh : 0 < h) (hL : 0 ≤ L) (hα : 1 ≤ α)
    (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K)
    (hmom : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ x ∂volume,
      (∫⁻ ω, ENNReal.ofReal ((u ((R:ℝ)-s).toNNReal ω x:ℝ)^q) ∂P) ≤ ENNReal.ofReal K) :
    Tendsto (fun n => ∫⁻ s in Ioc (0:ℝ) (T:ℝ), gridForwardRead P Q B X u V σ R T α j h n s) atTop
      (𝓝 (∫⁻ s in Ioc (0:ℝ) (T:ℝ), fixedForwardRead P Q B X u V σ R α j h s)) := by
  let M := ENNReal.ofReal ((1+K)*(heatKernel h 0*L)^(α-1)*L)
  have hb (n : ℕ) : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), gridForwardRead P Q B X u V σ R T α j h n s ≤ M := by
    filter_upwards [hmom,ae_restrict_mem measurableSet_Ioc] with s hm hss
    let t := s.toNNReal
    have ht : t ∈ Ioc 0 T := ⟨Real.toNNReal_pos.mpr hss.1,Real.toNNReal_le_iff_le_coe.mpr hss.2⟩
    have hcoe : (t:ℝ) = s := Real.coe_toNNReal _ hss.1.le
    have hleft : meshLeft T t n ≤ t := (meshIndex_cell hT ht n).2.1.le
    have hlag : h ≤ h+s-(meshLeft T t n:ℝ) := by
      have he := NNReal.coe_le_coe.mpr hleft
      linarith
    rw [gridForwardAt_eq hs]
    calc
      _ ≤ ∫⁻ ζ, M ∂Q := by
        apply lintegral_mono_ae
        filter_upwards [hcap] with ζ hz
        rw [gridForwardAt_physical hcX hT hTR hh n s hss ζ]
        by_cases hA : ζ ∈ aliveEvent σ (meshLeft T t n)
        · rw [if_pos hA]
          exact actualForwardRead_bound hX hu hh hlag hL hα hj hq hK _ _
            (hz _ hA (hleft.trans ht.2)) hm
        · rw [if_neg hA]
          exact bot_le
      _ = M := by simp
  apply tendsto_lintegral_of_dominated_convergence (fun _ => M)
    (fun n => gridForwardRead_meas hX hu hV α j n) hb
  · rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · filter_upwards [hmom,ae_restrict_mem measurableSet_Ioc] with s hm hss
    exact gridForward_time_limit hX hcX hu hV hcV hs hpre hcap hT hTR hh hL hα hj hq hK s hss hm

theorem actual_forward_fixedLag_from_moment (hX : Adapted F X) (hcX : ∀ᵐ ω ∂P, IsCadlag (fun a => X a ω))
    (hu : Paths.PredictableField F.predictable u)
    (ho : Outcome Q G f₀ μ V v η J α γ b ε L C T)
    (hT : 0 < T) (hTR : T ≤ R) (hh : 0 < h)
    (hq : b.index < q) (hK : 0 ≤ K)
    (hmom : ∀ᵐ p ∂(volume.restrict (Icc (((R-T:ℝ≥0):ℝ)) (R:ℝ))).prod volume,
      (∫⁻ ω, (u p.1.toNNReal ω p.2:ℝ≥0∞)^q ∂P) ≤ ENNReal.ofReal K) :
    let σ := first η T α v C
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1), gridForward P Q B X u V σ R (mesh T n) α b.index h i) atTop
      (𝓝 (∫⁻ s in Ioc (0:ℝ) (T:ℝ), fixedForwardRead P Q B X u V σ R α b.index h s)) := by
  intro σ
  have hs := ho.raw.stopped
  have hL : 0 ≤ L := by
    have hm : 0 ≤ mass μ := by rw [finite_mass_eq]; positivity
    linarith [ho.raw.level]
  have hcap : ∀ᵐ ζ ∂Q, ∀ t : ℝ≥0, (t:WithTop ℝ≥0) < σ ζ → t ≤ T → mass (V t ζ) ≤ L := by
    filter_upwards [ho.raw.before_mass] with ζ hz
    intro t ht hT'
    exact (hz t (ht.trans_le (min_le_left _ _)) hT').le
  have hj := zero_le_one.trans (branch_index_one_le b)
  have hm := reflected_density_moment hu hTR (hj.trans hq.le) hmom
  have ht := gridForward_fixedLag_read_limit (P:=P) (Q:=Q) (B:=B) hX hcX hu hs.adapted hs.paths
    hs.stopping hs.below hcap hT hTR hh hL ho.raw.alpha.1.le hj hq hK hm
  have he (n : ℕ) :
      (∑ i ∈ Finset.range (n+1), gridForward P Q B X u V σ R (mesh T n) α b.index h i) =
        ∫⁻ s in Ioc (0:ℝ) (T:ℝ), gridForwardRead P Q B X u V σ R T α b.index h n s :=
    gridForward_sum_read hX hcX hu hs.adapted hT hTR n α b.index h hh
  simpa only [he] using ht

variable [F.IsComplete P] [F.IsRightContinuous]
theorem actual_stable_forward_fixedLag {a : Stable.Index} {N : Stable.MarkedPRM a P F}
    (hx : Stable.LocalWeakSolution N γ ν₀ X u)
    (ho : Outcome Q G f₀ μ V v η J a.val γ b ε L C T)
    (hT : 0 < T) (hTR : T < R) (hh : 0 < h) (hq : b.index < q) (hqα : q < a.val) :
    let σ := first η T a.val v C
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1), gridForward P Q B X u V σ R (mesh T n) a.val b.index h i) atTop
      (𝓝 (∫⁻ s in Ioc (0:ℝ) (T:ℝ), fixedForwardRead P Q B X u V σ R a.val b.index h s)) := by
  intro σ
  have hR : 0 < (R:ℝ) := NNReal.coe_pos.mpr (hT.trans hTR)
  obtain ⟨K,hK,hm⟩ := SHEClosed.Actual.stable_predictable_window_mass hx hR
    ((branch_index_one_le b).trans hq.le) hqα
  let a₀ := ((R-T:ℝ≥0):ℝ)
  have ha₀ : 0 < a₀ := NNReal.coe_pos.mpr (tsub_pos_of_lt hTR)
  let K' := K*(1+a₀^(-q/2)*(ν₀.toMeasure.real univ)^q)
  have hK' : 0 ≤ K' := by unfold K'; positivity
  exact actual_forward_fixedLag_from_moment hx.paths.adapted hx.paths.cadlag hx.paths.predictable ho
    hT hTR.le hh hq hK' (hm a₀ ha₀)

theorem actual_gaussian_forward_fixedLag {N : WhiteNoise P F}
    (hx : Gaussian.WeakSolution N γ ν₀ X u)
    (ho : Outcome Q G f₀ μ V v η J 2 γ b ε L C T)
    (hT : 0 < T) (hTR : T < R) (hh : 0 < h) (hq : b.index < q) :
    let σ := first η T 2 v C
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1), gridForward P Q B X u V σ R (mesh T n) 2 b.index h i) atTop
      (𝓝 (∫⁻ s in Ioc (0:ℝ) (T:ℝ), fixedForwardRead P Q B X u V σ R 2 b.index h s)) := by
  intro σ
  have hR : 0 < (R:ℝ) := NNReal.coe_pos.mpr (hT.trans hTR)
  obtain ⟨K,hK,hm⟩ := SHEClosed.Actual.gaussian_predictable_window_mass hx hR
    ((branch_index_one_le b).trans hq.le)
  let a₀ := ((R-T:ℝ≥0):ℝ)
  have ha₀ : 0 < a₀ := NNReal.coe_pos.mpr (tsub_pos_of_lt hTR)
  let K' := K*(1+a₀^(-q/2)*(ν₀.toMeasure.real univ)^q)
  have hK' : 0 ≤ K' := by unfold K'; positivity
  exact actual_forward_fixedLag_from_moment hx.paths.adapted hx.paths.cadlag hx.paths.predictable ho
    hT hTR.le hh hq hK' (hm a₀ ha₀)

end G04.Dual.Grid
#print axioms G04.Dual.Grid.gridForward_fixedLag_read_limit
#print axioms G04.Dual.Grid.actual_forward_fixedLag_from_moment
#print axioms G04.Dual.Grid.actual_stable_forward_fixedLag
#print axioms G04.Dual.Grid.actual_gaussian_forward_fixedLag
