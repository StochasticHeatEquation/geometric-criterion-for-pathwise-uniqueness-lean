import R9Stable
import R9Rectangle
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Fields
open DotCM.Gate
open Classical
variable {α : Index}
open Unified Unified.Local16 G23.JointLaw
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
universe w
open SHEClosed.Actual.Tight
open DotCM.Mix (raw4 raw4_meas raw4_ok profile profile_closed fourth cond_sum)

open Unified.Local17 SHEUnified.Group11
open SHEUnified.Group11.Source (Z)
open DotCM.Mix (restore restore_mass restored_raw restore_focus sourceDiagnostics
  read_source outputBound originalZoom originalZoom_time)

open Unified.Local17.Zoom.Jump (markUnit)
open Unified.Mild Unified.Gaussian Unified.Conv
open scoped Unified.Conv
open SHEUnified.Group11.Source
open DotCM.Mix (profile_probability gridStart lossAt profileBudget jump_source_statistics supportedBox)

set_option maxHeartbeats 4300000 in
theorem stable_rectangle_change {γ ε C b₀ L₀ : ℝ} (ha : RootAux.Admissible α.val γ)
    (hε : 0 < ε) (hL : 0 < L₀)
    (hb : 0 < b₀) (hb' : b₀ < 1) (hC : 0 ≤ C) :
    let k := Physical.powerIndex α.val γ
    ∃ (c : ℝ) (hc : 1 < c), c < 1+ε ∧
    ∃ ξ₀ U δ A B p : ℝ, 0 < ξ₀ ∧ 1 ≤ U ∧ 0 < δ ∧ 0 < A ∧ 0 < B ∧ 0 < p ∧
    ∀ (b : Strong.Fixed α.val),
    ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
      (K : Strong.Laws MarkedData) (_ : IsMarkovKernel K) (r : Strong.Reader MarkedData)
      (_hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r),
    Strong.MarkedRestart.{0} α ρ r ∧
    let N := DS5.Config.driver α
    let P := DS5.Config.probLaw α
    let F := DS5.Config.F α
    ∀ (μ : Strong.State) (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) (x : ℝ) (_hx : |x| ≤ 1)
      (_hA : Icc (-2:ℝ) 2 ⊆ b.A)
      {n : ℕ} (_eq : (h:ℝ) = b₀^n) (_small : b.ξ ≤ (h:ℝ)^k * ξ₀)
      (V : DS5.Config.Sample α → ℝ) (_mv : Measurable[F s] V)
      (_bound : ∀ z, 0 ≤ V z ∧ V z ≤ (h:ℝ)^(k+1/2))
      (_support : ∀ z, 0 < V z → Screen h k x b₀ C L₀ n (atState r μ s (fullArray N .all z))),
    ∃ w : MarkedData → ℝ, Measurable[markPast N s] w ∧ V =ᵐ[P] w ∘ fullArray N .all ∧
    ∃ L T, Prepared N ρ r μ w s hh x hc L T ∧
    (0 < chance α c ∧ P[ticket N L | F s] =ᵐ[P] fun _ => chance α c) ∧

    Success N ρ w (atState r μ (s+h)) s h L T k x U δ A B p := by
  intro k
  obtain ⟨c,hc,hc',ξ₀,U,δ,A,B,p,hξ₀,hU,hδ,hA,hB,hp,Hmain⟩ :=
    stable_local_noise_change.{0} ha hε hL hb hb' hC
  refine ⟨c,hc,hc',ξ₀,U,δ,A,B,p,hξ₀,hU,hδ,hA,hB,hp,?_⟩
  intro b
  obtain ⟨ρ,hρ,K,hK,r,hr,hs,H⟩ := Hmain b
  refine ⟨ρ,hρ,K,hK,r,hr,hs,?_⟩
  intro N P F μ s h hh x hx ha' n eq small V mv bound support
  obtain ⟨w,mw,e,box,start⟩ := marked_rectangle α s eq mv bound support
  exact ⟨w,mw,e,H N μ s hh x hx ha' mw eq small box start⟩

end DotCM.Fields
#check @DotCM.Fields.stable_rectangle_change
#print axioms DotCM.Fields.stable_rectangle_change
