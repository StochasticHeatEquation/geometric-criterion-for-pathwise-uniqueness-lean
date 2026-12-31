import DS5Local09Identify
import DS5R16Grid

/-! Use the original R16 screen on any actual canonical solution, including
representatives which agree with the B106 path only almost everywhere. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open Unified.Local16 Unified.Local17 Unified.Stable Group17.StableArray
open G23.JointLaw (MarkedData MarkedLaw)
open DS5.Config (Sample probLaw driver)
open Unified.Local17.Zoom.Jump (markUnit)
open scoped NNReal ENNReal ProbabilityTheory
namespace DotCM.Fields.L09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 250000
universe w
variable {α : Stable.Index} {γ : ℝ} {b : Strong.Fixed α.val}
    {ρ : Measure MarkedData} {K : Strong.Laws MarkedData} [IsMarkovKernel K]
    {r : Strong.Reader MarkedData} {μ : Strong.State}
    {s h : ℝ≥0} {x c ε : ℝ} {hh : 0 < h} {hc : 1 < c}

open SHEClosed.Actual.Tight.Series (MarkedPath)
open DotCM.Gate
open RectangleScreen (Label)

theorem actual_rectangle {ε C b₀ L₀ : ℝ} (ha : RootAux.Admissible α.val γ)
    (hε : 0 < ε) (hL : 0 < L₀)
    (hb : 0 < b₀) (hb' : b₀ < 1) (hC : 0 ≤ C) :
    let k := Physical.powerIndex α.val γ
    ∃ (η : ℝ) (he : 0 < η) (hc : 1 < 1+η), η < ε ∧
    ∃ ξ₀ U δ A B p : ℝ, 0 < ξ₀ ∧ 1 ≤ U ∧ 0 < δ ∧ 0 < A ∧ 0 < B ∧ 0 < p ∧
    ∀ (b : Strong.Fixed α.val),
    ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
      (K : Strong.Laws MarkedData) (_ : IsMarkovKernel K) (r : Strong.Reader MarkedData)
      (_hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r),
    Strong.MarkedRestart.{0} α ρ r ∧
    let N := driver α
    let Z := fullArray N .all
    ∀ (μ : Strong.State) (X : Paths.Process (Sample α)) (u : Paths.Field (Sample α)),
    MarkedPath N b.scheme γ μ X u →
    ∀ (h : ℝ≥0) (hh : 0 < h) (n : ℕ), (h:ℝ) = b₀^n →
      b.ξ ≤ (h:ℝ)^k * ξ₀ → Icc (-2:ℝ) 2 ⊆ b.A →
      ∀ (β : ℝ) (V : Label h → Sample α → ℝ),
        DS5.RealRows.Eligible (DS5.Config.F α) X V k β L₀ b₀ C n →
        ∀ i : Label h,
          let s := RectangleScreen.t i - h
          let x := RectangleScreen.x i
          let Y := atState r μ (s+h)
          s+h = RectangleScreen.t i ∧
          ∃ w : MarkedData → ℝ, Measurable[markPast N s] w ∧ V i =ᵐ[probLaw α] w ∘ Z ∧
          ∃ L T, Prepared N ρ r μ w s hh x hc L T ∧
          (0 < chance α (1+η) ∧
            condExp (DS5.Config.F α s) (probLaw α) (ticket N L) =ᵐ[probLaw α]
              fun _ => chance α (1+η)) ∧
          Success N ρ w Y s h L T k x U δ A B p ∧
          RealCut X μ r s hh x he (V i) (win w Y L T h k x U δ A B) T p := by
  intro k
  obtain ⟨c,hc,hc',ξ₀,U,δ,A,B,p,hξ₀,hU,hδ,hA,hB,hp,main⟩ :=
    stable_local_noise_change.{0} ha hε hL hb hb' hC
  obtain ⟨η,he,rfl⟩ : ∃ η : ℝ, 0 < η ∧ c = 1+η := ⟨c-1,sub_pos.mpr hc,by ring⟩
  refine ⟨η,he,hc,by linarith,ξ₀,U,δ,A,B,p,hξ₀,hU,hδ,hA,hB,hp,?_⟩
  intro b
  obtain ⟨ρ,hρ,K,hK,r,hr,restart,go⟩ := main b
  refine ⟨ρ,hρ,K,hK,r,hr,restart,?_⟩
  intro N Z μ X u sol h hh n scale small room β V ev i s x Y
  obtain ⟨time,_,xl,xr⟩ := RectangleScreen.coordinates (NNReal.coe_pos.mpr hh) i
  have hu : (h:ℝ) ≤ 1 := scale.trans_le (pow_le_one₀ hb.le hb'.le)
  have hx : |x| ≤ 1 := abs_le.mpr ⟨xl,xr⟩
  have ht : h ≤ RectangleScreen.t i := NNReal.coe_le_coe.mp (by linarith)
  have mv : Measurable[DS5.Config.F α s] (V i) := by
    have m := ev.1 i
    rw [Real.toNNReal_coe] at m
    exact m
  have support : ∀ z, 0 < V i z → Screen h k x b₀ C L₀ n (X s z) := by
    intro z hz
    have a := ev.2.2.2 i z hz
    rw [Real.toNNReal_coe] at a
    exact a
  obtain ⟨w,mw,eq,box,grid⟩ :=
    marked_rectangle α s (U:=X s) scale mv (ev.2.1 i) support
  have same := (Strong.marked_original_map (b:=b) sol hr).2
  have onBox : ∀ᵐ z ∂probLaw α, 0 < w (Z z) →
      Physical.focus h k x (atState r μ s (Z z)) ∈ Local18.box L₀ := by
    filter_upwards [same,box] with z a e hz
    have hs : atState r μ s (Z z) = X s z := a s
    rw [hs]
    exact e hz
  have onGrid : ∀ᵐ z ∂probLaw α, 0 < w (Z z) →
      DotCM.Mix.gridEvent x k b₀ C n (atState r μ s (Z z)) := by
    filter_upwards [same,grid] with z a e hz
    have hs : atState r μ s (Z z) = X s z := a s
    rw [hs]
    exact e hz
  obtain ⟨L,T,pr,prob,ok⟩ :=
    go N μ s hh x hx room mw scale small onBox onGrid
  exact ⟨tsub_add_cancel_of_le ht,w,mw,eq,L,T,pr,prob,ok,
    identify_success (b:=b) ha hr sol he pr eq ok⟩

#check @actual_rectangle
#print axioms actual_rectangle
end DotCM.Fields.L09
