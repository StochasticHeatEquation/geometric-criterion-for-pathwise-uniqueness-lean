import Unified.DotTakeover.G04Laplace.G04GridForwardPointR4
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

def fixedForwardAt (P : Measure Ω) (B : Set Ω) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (V : Paths.Process E) (σ : E → WithTop ℝ≥0) (R : ℝ≥0)
    (α j h : ℝ) (s : ℝ) (ζ : E) : ℝ≥0∞ :=
  if (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ then
    actualForwardRead P B X u α j h ((R:ℝ)-s).toNNReal (Function.leftLim (fun t => V t ζ) s.toNNReal)
    else 0

theorem gridForwardAt_limit (hX : Adapted F X) (hcX : ∀ᵐ ω ∂P, IsCadlag (fun a => X a ω))
    (hu : Paths.PredictableField F.predictable u) (hV : Adapted G V)
    (hcV : ∀ᵐ ζ ∂Q, IsCadlag (fun a => V a ζ)) (hs : IsStoppingTime G σ) [G.IsRightContinuous]
    (hpre : ∀ᵐ ζ ∂Q, ∀ s ∈ Ioc (0:ℝ) (endTime T σ ζ:ℝ), pre V ζ s ≤ L)
    (hcap : ∀ᵐ ζ ∂Q, ∀ t : ℝ≥0, (t:WithTop ℝ≥0) < σ ζ → t ≤ T → mass (V t ζ) ≤ L)
    (hT : 0 < T) (hTR : T ≤ R) (hh : 0 < h) (hL : 0 ≤ L) (hα : 1 ≤ α)
    (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K)
    (s : ℝ) (hss : s ∈ Ioc (0:ℝ) (T:ℝ))
    (hmom : ∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal ((u ((R:ℝ)-s).toNNReal ω x:ℝ)^q) ∂P) ≤ ENNReal.ofReal K) :
    ∀ᵐ ζ ∂Q, Tendsto (fun n => gridForwardAt P B X u V σ R T α j h n s ζ) atTop
      (𝓝 (fixedForwardAt P B X u V σ R α j h s ζ)) := by
  let t := s.toNNReal
  have ht : t ∈ Ioc 0 T := ⟨Real.toNNReal_pos.mpr hss.1,Real.toNNReal_le_iff_le_coe.mpr hss.2⟩
  have hcoe : (t:ℝ) = s := Real.coe_toNNReal _ hss.1.le
  have hleft (n : ℕ) : meshLeft T t n ≤ t := (meshIndex_cell hT ht n).2.1.le
  have hlag (n : ℕ) : h ≤ h+s-(meshLeft T t n:ℝ) := by
    have h1 := NNReal.coe_le_coe.mpr (hleft n)
    linarith
  have hph (n : ℕ) (ζ : E) := gridForwardAt_physical (P:=P) (B:=B) (X:=X) (u:=u) (V:=V)
    (σ:=σ) (R:=R) (T:=T) (α:=α) (j:=j) hcX hT hTR hh n s hss ζ
  unfold fixedForwardAt
  filter_upwards [hcV,hpre,hcap] with ζ hz hp hc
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
#print axioms G04.Dual.Grid.gridForwardAt_limit
