import R5StableJoin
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
theorem stable_ordered {γ ε C q b₀ L₀ : ℝ} (ha : RootAux.Admissible α.val γ)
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
    let V := localPRM N s hh x
    let ξ := (h:ℝ)^(-k) * b.ξ
    let S := charge N s hh x hc ξ γ (ordinary_meas N (b:=b) ha hr μ mw h k)
    DotCM.Mix.FiniteCharge P S q ∧
    (|x| ≤ 1 → Icc (-2:ℝ) 2 ⊆ b.A →
      Icc (-(1/4):ℝ) (1/4) ⊆ (DotCM.Mix.zoomFixed b hh k x).A) ∧
    let Z₀ := fullArray N .all
    let D := oneWay L T ∘ Z₀
    let z := fun e => r (μ,e)
    let A₀ := {ω | 0 < w (Z₀ ω)}
    (∀ᵐ ω ∂P, ω ∈ A₀ → Order s (z ∘ Z₀) (z ∘ D) ω) →
    Edited V (DotCM.Mix.zoomFixed b hh k x) γ A₀ (view s h k x (z ∘ Z₀))
      (view s h k x (z ∘ D)) (read s h k x (z ∘ D)) (DotCM.Mix.finiteVersion S) →
      Success N ρ w (atState r μ (s+h)) s h L T k x U δ A B p := by
  intro k
  obtain ⟨c,hc,hc',ξ₀,U,δ,A,B,p,hξ₀,hU,hδ,hA,hB,hp,Hmain⟩ :=
    stable_weak.{w} ha hε hL hb hb' hC hq hqa
  refine ⟨c,hc,hc',ξ₀,U,δ,A,B,p,hξ₀,hU,hδ,hA,hB,hp,?_⟩
  intro b
  obtain ⟨ρ,hρ,K,hK,r,hr,hs,H⟩ := Hmain b
  refine ⟨ρ,hρ,K,hK,r,hr,hs,?_⟩
  intro Ω m P iP F N iF iR μ s h hh x w mw n eq small hbox start
  obtain ⟨L,T,hP,hchance,main⟩ := H N μ s hh x mw eq small hbox start
  refine ⟨L,T,hP,hchance,?_⟩
  intro V ξ S
  obtain ⟨hf,hu,J⟩ := main
  refine ⟨hf,hu,?_⟩
  intro Z₀ D z A₀ order upper
  obtain ⟨u,H₀,e,weak⟩ := stable_join N (b:=b) ha hr hP mw order upper
  exact J e weak

end DotCM.Fields
#check @DotCM.Fields.stable_ordered
#print axioms DotCM.Fields.stable_ordered
