import CMStablePhysical
import L08Weak.CMStableFromWeak
import L08Weak.CMSpatialData
import L08Weak.CMUpwardState

/-! Physical stable result from path data and the signed weak tests.
The single-mark edit determines the actual past, including the cut. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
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
theorem stable_weak {γ ε C q b₀ L₀ : ℝ} (ha : RootAux.Admissible α.val γ)
    (hε : 0 < ε) (hL : 0 < L₀)
    (hb : 0 < b₀) (hb' : b₀ < 1) (hC : 0 ≤ C)
    (hq : α.val*γ < q) (hqa : q < α.val) :
    let k := Physical.powerIndex α.val γ
    ∃ (c : ℝ) (hc : 1 < c), c < 1+ε ∧
    ∃ ξ₀ U δ A B p : ℝ, 0 < ξ₀ ∧ 1 ≤ U ∧ 0 < δ ∧ 0 < A ∧ 0 < B ∧ 0 < p ∧
    ∀ (b : Strong.Fixed α.val),
    ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
      (K : Strong.Laws MarkedData) (_ : IsMarkovKernel K) (r : Strong.Reader MarkedData)
      (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r),
    Strong.MarkedRestart.{w} α ρ r ∧
    ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} (N : MarkedPRM α P F) [F.IsComplete P] [F.IsRightContinuous]
      (μ : Strong.State) (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) (x : ℝ)
      {w : MarkedData → ℝ} (mw : Measurable[markPast N s] w)
      {n : ℕ} (_eq : (h:ℝ) = b₀^n) (_small : b.ξ ≤ (h:ℝ)^k * ξ₀)
    (_box : ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
       Physical.focus h k x (atState r μ s (fullArray N .all ω)) ∈ Local18.box L₀)
    (_start : ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
       DotCM.Mix.gridEvent x k b₀ C n (atState r μ s (fullArray N .all ω))),
    ∃ L T, Prepared N ρ r μ w s hh x hc L T ∧
    (0 < chance α c ∧ P[ticket N L | F s] =ᵐ[P] fun _ => chance α c) ∧
    let X := relative N r μ s h k x w L T
    let V := localPRM N s hh x
    let ξ := (h:ℝ)^(-k) * b.ξ
    let S := charge N s hh x hc ξ γ (ordinary_meas N (b:=b) ha hr μ mw h k)
    DotCM.Mix.FiniteCharge P S q ∧
    (|x| ≤ 1 → Icc (-2:ℝ) 2 ⊆ b.A →
      Icc (-(1/4):ℝ) (1/4) ⊆ (DotCM.Mix.zoomFixed b hh k x).A) ∧
    ∀ {u : Paths.Field Ω} {H : ℝ≥0 → Ω → ℝ → ℝ}
      (_d : DotCM.Mix.SpatialData P (originalZoom F s hh) γ X u H)
      (_weak : DotCMCompact.SignedMild.WeakSigned V H X 0 (DotCM.Mix.finiteVersion S)),
      Success N ρ w (atState r μ (s+h)) s h L T k x U δ A B p := by
  intro k
  obtain ⟨c,hc,hc',ξ₀,U,δ,A,B,p,hξ₀,hU,hδ,hA,hB,hp,Hmain⟩ :=
    stable_physical.{w} ha hε hL hb hb' hC hq hqa
  refine ⟨c,hc,hc',ξ₀,U,δ,A,B,p,hξ₀,hU,hδ,hA,hB,hp,?_⟩
  intro b
  obtain ⟨ρ,hρ,K,hK,r,hr,hs,H⟩ := Hmain b
  refine ⟨ρ,hρ,K,hK,r,hr,hs,?_⟩
  intro Ω m P iP F N iF iR μ s h hh x w mw n eq small hbox start
  obtain ⟨L,T,hP,hchance,main⟩ := H N μ s hh x mw eq small hbox start
  refine ⟨L,T,hP,hchance,?_⟩
  intro X V ξ S
  obtain ⟨hf,hu,J⟩ := main
  refine ⟨hf,hu,?_⟩
  intro u H₀ e weak
  have ad := marked_adapted N (b:=b) ha hr hP mw k
  have hz := marked_zero N (b:=b) ha hr hP k
  have ha₀ := zero_lt_one.trans ha.lower
  have hg := (div_pos zero_lt_one ha₀).trans_le ha.power
  have hj := (div_le_iff₀' ha₀).mp ha.power
  have hj' : α.val * γ ≤ 2 :=
    (mul_lt_of_lt_one_right ha₀ ha.sub).le.trans α.property.2.le
  have d := DotCM.Mix.make_field ha₀ hg.le hj hj' ad hz e
  have hs₁ : supportedBox P S := charge_support N s hh x hc ξ γ
    (ordinary_meas N (b:=b) ha hr μ mw h k)
  let : (originalZoom F s hh).IsComplete P := by unfold originalZoom; infer_instance
  let : (originalZoom F s hh).IsRightContinuous := by unfold originalZoom; infer_instance
  obtain ⟨J₀,M₀,d₁,hJ,hM,tests⟩ := DotCM.Mix.stable_equation d hf hs₁ weak
  exact J d₁ hJ hM tests

end DotCM.Gate
#check @DotCM.Gate.stable_weak
#print axioms DotCM.Gate.stable_weak
