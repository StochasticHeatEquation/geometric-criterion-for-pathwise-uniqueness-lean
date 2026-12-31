import CMOrdinaryRead

/-! Conditional local change on the marked input. The sampled term
is the actual left density of the ordinary reader. No conditional
moment bound on the changed mass is imposed. The equation, source
identity, ordinary sample and short backward estimates remain open. -/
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
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (N : MarkedPRM α P F) [F.IsComplete P] [F.IsRightContinuous] {h : ℝ≥0}
open SHEClosed.Actual.Tight
open DotCM.Mix (raw4 raw4_meas raw4_ok profile profile_closed fourth cond_sum)

open Unified.Local17 SHEUnified.Group11
open SHEUnified.Group11.Source (Z)
open DotCM.Mix (restore restore_mass restored_raw restore_focus sourceDiagnostics
  read_source outputBound originalZoom originalZoom_time)

open Unified.Local17.Zoom.Jump (markUnit)
variable {γ : ℝ} {b : Strong.Fixed α.val} {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws MarkedData} [IsMarkovKernel K] {r : Strong.Reader MarkedData}
    {w : MarkedData → ℝ} {s : ℝ≥0} {x c : ℝ}

open Unified.Mild Unified.Gaussian Unified.Conv
open scoped Unified.Conv
open SHEUnified.Group11.Source
open DotCM.Mix (profile_probability gridStart lossAt profileBudget jump_source_statistics supportedBox)

set_option maxHeartbeats 4700000 in
theorem stable_from_sample (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (mw : Measurable[markPast N s] w)
    {k C q U D b₀ θ : ℝ} {n : ℕ} (eq : (h:ℝ) = b₀^n)
    (hb : 0 < b₀) (hb' : b₀ ≤ 1) (hk : 0 ≤ k) (hC : 0 ≤ C) (hu : 1 ≤ U)
    (hq : α.val*γ < q) (hqa : q < α.val) (ht : 0 ≤ θ) (ht' : θ < 1) (hd : 0 ≤ D)
    (start : ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
       gridStart x k b₀ C n (atState r μ s (fullArray N .all ω)))
    (hm : ∀ i ≤ n,
      let g := fun ω => lossAt x k b₀ q n i (atState r μ s (fullArray N .all ω))
        (atState r μ (s+h) (fullArray N .all ω))
      Integrable g P ∧ ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) → P[g | F s] ω ≤ D*θ^i) :
    ∃ L T, Prepared N ρ r μ w s hh x hc L T ∧
    (0 < chance α c ∧ P[ticket N L | F s] =ᵐ[P] fun _ => chance α c) ∧
    let X := relative N r μ s h k x w L T
    let V := localPRM N s hh x
    let f := ordinaryAt N r μ w h k
    let Y := sample N s hh x hc f 0
    let ξ := (h:ℝ)^(-k) * b.ξ
    ∀ {S : Kernel Ω Z} {u : Paths.Field Ω} {H : ℝ≥0 → Ω → ℝ → ℝ}
      {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}
      (_d : Source.Moment.Data P (originalZoom F s hh) α.val γ q 1 S X u H J M)
      (_j : Compensated V (markedSlice (fun ω t y => H t ω y) 0 1 univ) J)
      (_z : Tail.Jump basis V (Pair.heat 1 H) 0 1 univ M)
      (_weak : ∀ {v : ℝ≥0}, v ≤ 1 → ∀ {φ}, IsTest φ →
        ∃ I, Compensated V (marked H 1 (block 0 v φ)) I ∧
          ∀ᵐ ω ∂P, IntegrableOn (drift X φ ω) (Ioc (0:ℝ) (v:ℝ)) volume ∧
            pair (X v ω) φ = 1/2 * (∫ y in Ioc (0:ℝ) (v:ℝ), drift X φ ω y)
              + (I 1 ω + ∫ z, block 0 v φ z ∂S ω))
      (_hs : supportedBox P S)
      (_src : ∀ᵐ ω ∂P, (S ω univ).toReal = changedMass α c ξ γ Y (markAt N s hh x hc) ω)
      (_iv : Integrable Y P) (_iq : Integrable (fun ω => Y ω ^ q) P)
      {R M₀ m₀ : ℝ} (_hR : 0 < R) (_small : R^(1-γ)*ξ^γ + R^(1-q)*M₀ ≤ m₀/2)
      (_ord : ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
        m₀ ≤ P[Y | F s] ω ∧ P[fun z => Y z ^ q | F s] ω ≤ M₀)
      {δ A B ε p : ℝ} (_hδ : 0 < δ) (_hA : 0 < A) (_hB : 0 < B) (_hp : 0 < p)
      (_cost : let B₀ := ENNReal.ofReal ((c-1)^q*(1+M₀))
               let d := outputBound (Pair.price 1 α.val γ q (Pair.jumpK α q)) B₀
               δ + (A^(q-1))⁻¹*d + A/B*d + A*ε + A*p ≤ (m₀/2)/(R^(1-γ)/gain α c))
      (_hcap : profileBudget b₀ k C q D θ / U^q ≤ ε),
      0 < p ∧ Success N ρ w (atState r μ (s+h)) s h L T k x U δ A B p := by
  obtain ⟨L,T,pr,Hmain⟩ := stable_from_equation N (b:=b) ha hr μ s hh x hc mw eq
    hb hb' hk hC hu hq hqa ht ht' hd start hm
  refine ⟨L,T,pr,trial_array N μ pr,?_⟩
  intro X V f Y ξ S u H J M d j z weak hs src iv iq R M₀ m₀ hR small ord δ A B ε p hδ hA hB hp cost hcap
  have mf := ordinary_meas N (b:=b) ha hr μ mw h k
  obtain ⟨_,_,hg,hg'⟩ := ha
  have hα := zero_lt_one.trans α.property.1
  have h1 : 1 < q := lt_of_le_of_lt (by rw [mul_comm]; exact (div_le_iff₀ hα).mp hg) hq
  have hg0 := lt_of_lt_of_le (div_pos zero_lt_one hα) hg
  have hξ : 0 ≤ ξ := mul_nonneg (by positivity) b.pos.le
  have bound := moment_pair N s hh x hc hξ hg0 hg' h1 hR small mf
    (ordinary_nonneg N r μ w h k) (E:={ω | 0 < w (fullArray N .all ω)})
    (S:=S) d.moment.ne src iv iq ord
  exact ⟨hp,Hmain d j z weak hs ENNReal.ofReal_ne_top bound hδ hA hB cost hcap⟩

end DotCM.Gate
#check @DotCM.Gate.stable_from_sample
#print axioms DotCM.Gate.stable_from_sample
