import Unified.DotTakeover.G04Laplace.G04ForwardReadLimitR1
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
namespace G04.Dual.Grid

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {V : Paths.Process E} {σ : E → WithTop ℝ≥0} {R T : ℝ≥0} {B : Set Ω}
    {α j q K L h : ℝ}

def fixedForwardRead (P : Measure Ω) (Q : Measure E) (B : Set Ω) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (V : Paths.Process E) (σ : E → WithTop ℝ≥0) (R : ℝ≥0)
    (α j h : ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ζ, if (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ then
    actualForwardRead P B X u α j h ((R:ℝ)-s).toNNReal (Function.leftLim (fun t => V t ζ) s.toNNReal)
    else 0 ∂Q

def gridForwardAt (P : Measure Ω) (B : Set Ω) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (V : Paths.Process E) (σ : E → WithTop ℝ≥0) (R T : ℝ≥0) (α j h : ℝ)
    (n : ℕ) (s : ℝ) (ζ : E) : ℝ≥0∞ :=
  let k := meshIndex T n s.toNNReal
  (aliveEvent σ (mesh T n k)).indicator (fun ζ =>
    forwardRead P B X u (V (mesh T n k)) R (R-mesh T n k) α j h (((R:ℝ)-s).toNNReal,ζ)) ζ

theorem gridForwardAt_meas (hX : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (hV : Adapted G V) (hs : IsStoppingTime G σ) [G.IsRightContinuous] (n : ℕ) (s : ℝ) :
    Measurable (gridForwardAt P B X u V σ R T α j h n s) := by
  let k := meshIndex T n s.toNNReal
  have h0 := forwardRead_meas (P:=P) (B:=B) hX hu (V (mesh T n k)) ((hV _).mono (G.le _) le_rfl)
    R (R-mesh T n k) α j h
  exact (h0.comp (measurable_const.prodMk measurable_id)).indicator (G.le _ _ (aliveEvent_meas hs _))

theorem gridForwardAt_eq (hs : IsStoppingTime G σ) [G.IsRightContinuous] (n : ℕ) (s : ℝ) :
    gridForwardRead P Q B X u V σ R T α j h n s =
      ∫⁻ ζ, gridForwardAt P B X u V σ R T α j h n s ζ ∂Q := by
  unfold gridForwardRead gridForwardAt
  exact (lintegral_indicator (G.le _ _ (aliveEvent_meas hs _)) _).symm

theorem gridForwardAt_physical (hcX : ∀ᵐ ω ∂P, IsCadlag (fun a => X a ω))
    (hT : 0 < T) (hTR : T ≤ R) (hh : 0 < h) (n : ℕ) (s : ℝ)
    (hs : s ∈ Ioc (0:ℝ) (T:ℝ)) (ζ : E) :
    gridForwardAt P B X u V σ R T α j h n s ζ =
      if ζ ∈ aliveEvent σ (meshLeft T s.toNNReal n) then
        actualForwardRead P B X u α j (h+s-(meshLeft T s.toNNReal n:ℝ)) ((R:ℝ)-s).toNNReal
          (V (meshLeft T s.toNNReal n) ζ) else 0 := by
  let t := s.toNNReal
  have ht : t ∈ Ioc 0 T := ⟨Real.toNNReal_pos.mpr hs.1,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
  have hcoe : (t:ℝ) = s := Real.coe_toNNReal _ hs.1.le
  have htm : t ≤ R := ht.2.trans hTR
  have htime : ((R:ℝ)-s).toNNReal = R-t := by
    rw [← hcoe,← NNReal.coe_sub htm,Real.toNNReal_coe]
  have hleft : meshLeft T t n ≤ t := (meshIndex_cell hT ht n).2.1.le
  have hlR : meshLeft T t n ≤ R := hleft.trans htm
  have hqq : ((R:ℝ)-s).toNNReal ≤ R-meshLeft T t n := by
    rw [htime]
    exact tsub_le_tsub_left hleft _
  have hlag : h+((R-meshLeft T t n:ℝ≥0):ℝ)-(((R:ℝ)-s).toNNReal:ℝ) =
      h+s-(meshLeft T t n:ℝ) := by
    rw [htime,NNReal.coe_sub hlR,NNReal.coe_sub htm,hcoe]
    ring
  have he := forwardRead_eq (P:=P) (B:=B) (u:=u) hcX (V (meshLeft T t n)) R (R-meshLeft T t n)
    α j h (((R:ℝ)-s).toNNReal,ζ) hqq tsub_le_self hh
  change (aliveEvent σ (meshLeft T t n)).indicator (fun ζ =>
    forwardRead P B X u (V (meshLeft T t n)) R (R-meshLeft T t n) α j h (((R:ℝ)-s).toNNReal,ζ)) ζ = _
  by_cases hz : ζ ∈ aliveEvent σ (meshLeft T t n)
  · rw [indicator_of_mem hz,if_pos hz,he]
    simp only [Prod.fst,Prod.snd,hlag,actualForwardRead,t]
  · rw [indicator_of_notMem hz,if_neg hz]

theorem gridForward_time_limit (hX : Adapted F X) (hcX : ∀ᵐ ω ∂P, IsCadlag (fun a => X a ω))
    (hu : Paths.PredictableField F.predictable u) (hV : Adapted G V)
    (hcV : ∀ᵐ ζ ∂Q, IsCadlag (fun a => V a ζ)) (hs : IsStoppingTime G σ) [G.IsRightContinuous]
    (hpre : ∀ᵐ ζ ∂Q, ∀ s ∈ Ioc (0:ℝ) (endTime T σ ζ:ℝ), pre V ζ s ≤ L)
    (hcap : ∀ᵐ ζ ∂Q, ∀ t : ℝ≥0, (t:WithTop ℝ≥0) < σ ζ → t ≤ T → mass (V t ζ) ≤ L)
    (hT : 0 < T) (hTR : T ≤ R) (hh : 0 < h) (hL : 0 ≤ L) (hα : 1 ≤ α)
    (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K)
    (s : ℝ) (hss : s ∈ Ioc (0:ℝ) (T:ℝ))
    (hmom : ∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal ((u ((R:ℝ)-s).toNNReal ω x:ℝ)^q) ∂P) ≤ ENNReal.ofReal K) :
    Tendsto (fun n => gridForwardRead P Q B X u V σ R T α j h n s) atTop
      (𝓝 (fixedForwardRead P Q B X u V σ R α j h s)) := by
  let t := s.toNNReal
  have ht : t ∈ Ioc 0 T := ⟨Real.toNNReal_pos.mpr hss.1,Real.toNNReal_le_iff_le_coe.mpr hss.2⟩
  have hcoe : (t:ℝ) = s := Real.coe_toNNReal _ hss.1.le
  have hleft (n : ℕ) : meshLeft T t n ≤ t := (meshIndex_cell hT ht n).2.1.le
  have hlag (n : ℕ) : h ≤ h+s-(meshLeft T t n:ℝ) := by
    have h1 := NNReal.coe_le_coe.mpr (hleft n)
    linarith
  have hph (n : ℕ) (ζ : E) := gridForwardAt_physical (P:=P) (B:=B) (X:=X) (u:=u) (V:=V)
    (σ:=σ) (R:=R) (T:=T) (α:=α) (j:=j) hcX hT hTR hh n s hss ζ
  have hbound (n : ℕ) : ∀ᵐ ζ ∂Q, gridForwardAt P B X u V σ R T α j h n s ζ ≤
      ENNReal.ofReal ((1+K)*(heatKernel h 0*L)^(α-1)*L) := by
    filter_upwards [hcap] with ζ hz
    rw [hph]
    by_cases hA : ζ ∈ aliveEvent σ (meshLeft T t n)
    · rw [if_pos hA]
      exact actualForwardRead_bound hX hu hh (hlag n) hL hα hj hq hK _ _
        (hz _ hA ((hleft n).trans ht.2)) hmom
    · rw [if_neg hA]
      exact bot_le
  simp_rw [gridForwardAt_eq hs]
  unfold fixedForwardRead
  apply tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal ((1+K)*(heatKernel h 0*L)^(α-1)*L))
    (fun n => gridForwardAt_meas hX hu hV hs n s) hbound
  · rw [lintegral_const,measure_univ,mul_one]
    exact ENNReal.ofReal_ne_top
  · filter_upwards [hcV,hpre,hcap] with ζ hz hp hc
    by_cases hlive : (t:WithTop ℝ≥0) ≤ σ ζ
    · have ha (n : ℕ) := mesh_alive_of_live hT ht hlive n
      have hmass (n : ℕ) := hc (meshLeft T t n) (ha n) ((hleft n).trans ht.2)
      have hp0 : mass (Function.leftLim (fun a => V a ζ) t) ≤ L := by
        have hh' := hp s ⟨hss.1,by
          rw [← hcoe]
          exact NNReal.coe_le_coe.mpr (live_endTime ht.2 ζ hlive)⟩
        exact hh'
      have hδ := mesh_left_lag hT ht h
      simp only [hcoe] at hδ
      have ht' := actualForwardRead_tendsto (B:=B) hX hu hh hL hα hj hq hK ((R:ℝ)-s).toNNReal
        (fun n => V (meshLeft T t n) ζ) (Function.leftLim (fun a => V a ζ) t)
        (fun n => h+s-(meshLeft T t n:ℝ)) hδ hlag (mesh_left_state hT ht hz) hmass hp0 hmom
      change Tendsto (fun n => gridForwardAt P B X u V σ R T α j h n s ζ) atTop
        (𝓝 (if (t:WithTop ℝ≥0) ≤ σ ζ then actualForwardRead P B X u α j h ((R:ℝ)-s).toNNReal
          (Function.leftLim (fun a => V a ζ) t) else 0))
      rw [if_pos hlive]
      have hEq (n : ℕ) : gridForwardAt P B X u V σ R T α j h n s ζ =
          actualForwardRead P B X u α j (h+s-(meshLeft T t n:ℝ)) ((R:ℝ)-s).toNNReal
            (V (meshLeft T t n) ζ) := (hph n ζ).trans (if_pos (ha n))
      simpa only [hEq] using ht'
    · have hdead : σ ζ < (t:WithTop ℝ≥0) := lt_of_not_ge hlive
      change Tendsto (fun n => gridForwardAt P B X u V σ R T α j h n s ζ) atTop
        (𝓝 (if (t:WithTop ℝ≥0) ≤ σ ζ then actualForwardRead P B X u α j h ((R:ℝ)-s).toNNReal
          (Function.leftLim (fun a => V a ζ) t) else 0))
      rw [if_neg hlive]
      refine tendsto_congr' ?_ |>.mpr tendsto_const_nhds
      filter_upwards [mesh_eventually_dead hT ht hdead] with n hn
      rw [hph,if_neg hn]

end G04.Dual.Grid
#print axioms G04.Dual.Grid.gridForwardAt_meas
#print axioms G04.Dual.Grid.gridForwardAt_eq
#print axioms G04.Dual.Grid.gridForwardAt_physical
#print axioms G04.Dual.Grid.gridForward_time_limit
