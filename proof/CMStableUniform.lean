import CMSourceCharge
import CMUniformConstants

/-! Fixed constants precede the PRM, regularization, initial measure
and scale. The kernel in the weak identity is the actual single
atom. Inputs still required are the positive-difference equation,
ordinary sampled moments and backward short heat estimates. -/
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
theorem stable_uniform {γ c k C q D b₀ θ M₀ m₀ : ℝ} (ha : RootAux.Admissible α.val γ)
    (hc : 1 < c) (hm₀ : 0 < m₀) (hM₀ : 0 ≤ M₀)
    (hb : 0 < b₀) (hb' : b₀ ≤ 1) (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hq : α.val*γ < q) (hqa : q < α.val) (ht : 0 ≤ θ) (ht' : θ < 1) (hd : 0 ≤ D) :
    ∃ ξ₀ U δ A B p : ℝ, 0 < ξ₀ ∧ 1 ≤ U ∧ 0 < δ ∧ 0 < A ∧ 0 < B ∧ 0 < p ∧
    ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} (N : MarkedPRM α P F) [F.IsComplete P] [F.IsRightContinuous]
      {b : Strong.Fixed α.val} {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
      {K : Strong.Laws MarkedData} [IsMarkovKernel K] {r : Strong.Reader MarkedData}
      (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
      (μ : Strong.State) (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) (x : ℝ)
      {w : MarkedData → ℝ} (mw : Measurable[markPast N s] w)
      {n : ℕ} (_eq : (h:ℝ) = b₀^n) (_small : (h:ℝ)^(-k) * b.ξ ≤ ξ₀)
    (_start : ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
       gridStart x k b₀ C n (atState r μ s (fullArray N .all ω)))
    (_hm : ∀ i ≤ n,
      let g := fun ω => lossAt x k b₀ q n i (atState r μ s (fullArray N .all ω))
        (atState r μ (s+h) (fullArray N .all ω))
      Integrable g P ∧ ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) → P[g | F s] ω ≤ D*θ^i),
    ∃ L T, Prepared N ρ r μ w s hh x hc L T ∧
    (0 < chance α c ∧ P[ticket N L | F s] =ᵐ[P] fun _ => chance α c) ∧
    let X := relative N r μ s h k x w L T
    let V := localPRM N s hh x
    let f := ordinaryAt N r μ w h k
    let Y := sample N s hh x hc f 0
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
              + (I 1 ω + ∫ z, block 0 v φ z ∂S ω))
      (_iv : Integrable Y P) (_iq : Integrable (fun ω => Y ω ^ q) P)
      (_ord : ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
        m₀ ≤ P[Y | F s] ω ∧ P[fun z => Y z ^ q | F s] ω ≤ M₀),
      Success N ρ w (atState r μ (s+h)) s h L T k x U δ A B p := by
  have hα := zero_lt_one.trans α.property.1
  obtain ⟨_,_,hg,hg'⟩ := ha
  have ha : RootAux.Admissible α.val γ := ⟨α.property.1,α.property.2.le,hg,hg'⟩
  have h1 : 1 < q := lt_of_le_of_lt (by rw [mul_comm]; exact (div_le_iff₀ hα).mp hg) hq
  have hg0 := lt_of_lt_of_le (div_pos zero_lt_one hα) hg
  obtain ⟨ξ₀,R,U,δ,A,B,ε,p,hξ₀,hR,hU,hδ,hA,hB,_,hp,Hsmall,cost,hcap⟩ :=
    marked_constants α b₀ k C D θ hc hm₀ hM₀ hg0 h1
  refine ⟨ξ₀,U,δ,A,B,p,hξ₀,hU,hδ,hA,hB,hp,?_⟩
  intro Ω m P iP F N iF iR b ρ iρ K iK r hr μ s h hh x w mw n eq small start hm
  obtain ⟨L,T,pr,ch,Hmain⟩ := stable_from_sample N (b:=b) ha hr μ s hh x hc mw eq
    hb hb' hk hC hU hq hqa ht ht' hd start hm
  refine ⟨L,T,pr,ch,?_⟩
  intro X V f Y ξ S u H J M d j z weak iv iq ord
  have mf := ordinary_meas N (b:=b) ha hr μ mw h k
  have hξ : 0 ≤ ξ := mul_nonneg (by positivity) b.pos.le
  have hs : supportedBox P S := charge_support N s hh x hc ξ γ mf
  have src := ae_of_all P (charge_mass N s hh x hc hξ hg0 hg' mf
    (ordinary_nonneg N r μ w h k))
  exact (Hmain d j z weak hs src iv iq hR (Hsmall ξ ⟨hξ,small⟩) ord hδ hA hB hp cost hcap).2

end DotCM.Gate
#check @DotCM.Gate.stable_uniform
#print axioms DotCM.Gate.stable_uniform
