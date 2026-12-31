import CMStableGiven
import CMReaderProfile

/-! Local stable reduction for the actual B106 input. The branch,
the clocks and the source statistics all refer to the same original
PRM, after the deterministic restart and zoom. The compensated and
mild identities and conditional source and backward estimates remain
explicit hypotheses. -/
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

def localPRM (s : ℝ≥0) (hh : 0 < h) (x : ℝ) : MarkedPRM α P (originalZoom F s hh) :=
  Zoom.Jump.scaledPRM (Shift.randomPRM N (τ:=fun _ => s) (Strong.at_stop F s)) hh x

theorem reader_profile
    (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) (mw : Measurable[markPast N s] w)
    {x k C q A D b₀ θ : ℝ} {n : ℕ} (eq : (h:ℝ) = b₀^n)
    (hb : 0 < b₀) (hb' : b₀ ≤ 1) (hk : 0 ≤ k) (hc : 0 ≤ C) (hu : 0 < A) (hq : 0 < q)
    (ht : 0 ≤ θ) (ht' : θ < 1) (hd : 0 ≤ D)
    (start : ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
       gridStart x k b₀ C n (atState r μ s (fullArray N .all ω)))
    (hm : ∀ i ≤ n,
      let g := fun ω => lossAt x k b₀ q n i (atState r μ s (fullArray N .all ω))
        (atState r μ (s+h) (fullArray N .all ω))
      Integrable g P ∧ ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) → P[g | F s] ω ≤ D*θ^i) :
    ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
      P[ticket N (atState r μ (s+h) ⁻¹' profile h x k A)ᶜ | F s] ω ≤
        profileBudget b₀ k C q D θ / A^q := by
  have me : MeasurableSet[F s] {ω | 0 < w (fullArray N .all ω)} :=
    measurableSet_lt measurable_const (mw.comp (mark_known N s))
  have my := ((state_known N ha hr μ (s+h)).mono (markPast_le N _) le_rfl).comp
    (fullArray_meas_filtered N .all)
  rw [eq]
  exact profile_probability hb hb' hk hc hu hq ht ht' hd me (atState r μ s ∘ fullArray N .all)
    _ my start hm

set_option maxHeartbeats 4700000 in
theorem stable_from_equation (ha : RootAux.Admissible α.val γ)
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
    let X := relative N r μ s h k x w L T
    let V := localPRM N s hh x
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
      {c₀ δ A B ε p : ℝ} {B₀ : ℝ≥0∞} (_hL : B₀ ≠ ∞)
      (_hi : ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
        c₀ ≤ (condLExp (F s) P (fun z => S z univ) ω).toReal ∧
        condLExp (F s) P (fun z => S z univ ^ q) ω ≤ B₀)
      (_hδ : 0 < δ) (_hA : 0 < A) (_hB : 0 < B)
      (_cost : let d := outputBound (Pair.price 1 α.val γ q (Pair.jumpK α q)) B₀
               δ + (A^(q-1))⁻¹*d + A/B*d + A*ε + A*p ≤ c₀)
      (_hcap : profileBudget b₀ k C q D θ / U^q ≤ ε),
      Success N ρ w (atState r μ (s+h)) s h L T k x U δ A B p := by
  obtain ⟨L,T,pr⟩ := stable_input N ha hr μ s hh x hc mw
  refine ⟨L,T,pr,?_⟩
  intro X V S u H J M d j z weak hs c₀ δ A B ε p B₀ hL hi hδ hA hB cost hcap
  obtain ⟨_,_,hg,hg'⟩ := ha
  have hα := zero_lt_one.trans α.property.1
  have h1 : 1 < q := lt_of_le_of_lt (by rw [mul_comm]; exact (div_le_iff₀ hα).mp hg) hq
  have hp := reader_profile N (b:=b) ⟨α.property.1,α.property.2.le,hg,hg'⟩ hr μ s mw
    eq hb hb' hk hC (zero_lt_one.trans_le hu) (zero_lt_one.trans h1) ht ht' hd start hm
  let : (originalZoom F s hh).IsComplete P := by unfold originalZoom; infer_instance
  let : (originalZoom F s hh).IsRightContinuous := by unfold originalZoom; infer_instance
  have hst := jump_source_statistics (D:=V) d hg hg' hq hqa j z weak hs
  have hG : originalZoom F s hh 0 = F s := by rw [originalZoom_time,mul_zero,add_zero]
  have hx := (d.adapted 1).mono ((originalZoom F s hh).le _) le_rfl
  apply stable_from_estimates N (b:=b) ⟨α.property.1,α.property.2.le,hg,hg'⟩ hr μ s hh x hc
    mw pr k U hδ hA hB h1 cost
  apply terminal_of_source N hG (show (0:ℝ) < h from hh) (k+1/2) x k U _ w _ h1.le hL hx hst
    d.moment.ne hi (ae_of_all _ (relative_restore N hh s k x r μ w L T))
  filter_upwards [hp] with ω hω hw
  exact (hω hw).trans hcap

end DotCM.Gate
#check @DotCM.Gate.reader_profile
#print axioms DotCM.Gate.reader_profile
#check @DotCM.Gate.stable_from_equation
#print axioms DotCM.Gate.stable_from_equation
