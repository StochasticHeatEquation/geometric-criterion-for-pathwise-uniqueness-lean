import CMStableReaderHeat
import CMUneditedMark

/-! Uniform stable conclusion with full-band moments proved using only
the positive-weight boxed initial state and the unedited marked reader. -/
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
theorem stable_boxed {γ ε C q b₀ L₀ : ℝ} (ha : RootAux.Admissible α.val γ)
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
      {n : ℕ} (_eq : (h:ℝ) = b₀^n) (_small : (h:ℝ)^(-k) * b.ξ ≤ ξ₀)
    (_box : ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
       Physical.focus h k x (atState r μ s (fullArray N .all ω)) ∈ Local18.box L₀)
    (_start : ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
       gridStart x k b₀ C n (atState r μ s (fullArray N .all ω))),
    ∃ L T, Prepared N ρ r μ w s hh x hc L T ∧
    (0 < chance α c ∧ P[ticket N L | F s] =ᵐ[P] fun _ => chance α c) ∧
    let X := relative N r μ s h k x w L T
    let V := localPRM N s hh x
    let ξ := (h:ℝ)^(-k) * b.ξ
    let S := charge N s hh x hc ξ γ (ordinary_meas N (b:=b) ha hr μ mw h k)
    ∀ {u : Paths.Field Ω} {H : ℝ≥0 → Ω → ℝ → ℝ}
      {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}
      (_d : Source.Moment.Data P (originalZoom F s hh) α.val γ q 1 S X u H J M)
      (_j : Compensated V (markedSlice (fun ω t y => H t ω y) 0 1 univ) J)
      (_z : Tail.Jump basis V (Pair.heat 1 H) 0 1 univ M)
      (_weak : ∀ {v : ℝ≥0}, v ≤ 1 → ∀ {φ}, IsTest φ →
        ∃ I, Compensated V (marked H 1 (block 0 v φ)) I ∧
          ∀ᵐ ω ∂P, IntegrableOn (drift X φ ω) (Ioc (0:ℝ) (v:ℝ)) volume ∧
            pair (X v ω) φ = 1/2 * (∫ y in Ioc (0:ℝ) (v:ℝ), drift X φ ω y)
              + (I 1 ω + ∫ z, block 0 v φ z ∂S ω)),
      Success N ρ w (atState r μ (s+h)) s h L T k x U δ A B p := by
  intro k
  obtain ⟨l,U₀,hl,hl',heat⟩ := SHEUnified.Group24.Boxed.boxed_heat_means hL
  obtain ⟨c,hc,hc',ξ₀,U,δ,A,B,p,hξ₀,hU,hδ,hA,hB,hp,Hmain⟩ :=
    stable_reader_heat.{w} ha hε hl (DotCM.Mix.boxPower_nonneg α.val γ q L₀) hb hb' hC hq hqa
  refine ⟨c,hc,hc',ξ₀,U,δ,A,B,p,hξ₀,hU,hδ,hA,hB,hp,?_⟩
  intro b
  obtain ⟨ρ,hρ,K,hK,r,hr,hs,H⟩ := Hmain b
  refine ⟨ρ,hρ,K,hK,r,hr,hs,?_⟩
  intro Ω m P iP F N iF iR μ s h hh x w mw n eq small hbox start
  obtain ⟨L,T,hP,hchance,J⟩ := H N μ s hh x mw eq small start
  refine ⟨L,T,hP,hchance,?_⟩
  have h1 : 1 ≤ q := ((div_le_iff₀' (zero_lt_one.trans ha.lower)).mp ha.power).trans hq.le
  have hi := unedited_mark_band N (b:=b) ha hr (show DS5.Physical.HeatBox L₀ l U₀ from heat)
    hl hl' h1 hqa μ s hh mw x hc hbox
  intro X V ξ S u A₀ J₀ M₀ d j z weak
  exact J d j z weak hi

end DotCM.Gate
#check @DotCM.Gate.stable_boxed
#print axioms DotCM.Gate.stable_boxed
