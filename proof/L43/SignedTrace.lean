import L43.SignedAdj

/-! The omitted diagonal in the strip is retained in the reading. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Signed43
open Unified Unified.Stable Unified.Tail Unified.Conv Unified.Couple.Lip
open Unified.Theory10 SHEUnified.R2 Unified.Theory07.Killing
open Unified.DotTakeover.L44
open Unified.Theory11.BandClosure (freeK)
open scoped Unified.Conv
set_option maxHeartbeats 1000000
variable {K : RowK} {d θ θ' : ℝ} {T S : ℝ≥0} {j w g ψ χ : Test}
    {μ : Measure Point} {f : Point → ℝ}
open Unified.Theory11.BandClosure hiding spread
open Unified.Theory11.BandClosure.A2 (Pt Dom liftPoint lift_meas physical endpoint)
variable {O : Option (ℝ × ℝ)} {φ : ℝ → ℝ}

theorem endpoint_before (O : Option (ℝ × ℝ)) (S : ℝ≥0) (φ : ℝ → ℝ) :
    beforeTest S (endpoint (physical O) S φ) := by
  cases O with
  | none => exact before_free _ _
  | some I => exact before_killed (openInterval I) _ _

theorem past_test (O : Option (ℝ × ℝ)) (d : ℝ) (φ : ℝ → ℝ) (x : ST) (h : x.1 ≠ S) :
    A2.test (physical O) d S φ (liftPoint x) =
      damped d S (endpoint (physical O) S φ) x := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [damped,damp,NNReal.coe_sub h.le]
    exact A2.exp_test _ d h φ x.2
  rw [damped,endpoint_before O S φ x h,mul_zero]
  apply A2.test_zero _ _ (q := liftPoint x)
  exact fun e => h.not_gt (NNReal.coe_lt_coe.mp e.2)

theorem test_delta (O : Option (ℝ × ℝ)) (d : ℝ) (S : ℝ≥0) (φ : ℝ → ℝ) (x : ST) :
    endpoint (physical O) S φ x - damped d S (endpoint (physical O) S φ) x =
    A2.test (physical O) 0 S φ (liftPoint x) - A2.test (physical O) d S φ (liftPoint x) := by
  by_cases h : x.1 = S
  · obtain ⟨s,y⟩ := x
    change s = S at h
    subst s
    have hn : ¬ (0 ≤ (liftPoint (S,y)).1 ∧ (liftPoint (S,y)).1 < (S:ℝ)) :=
      fun e => (lt_irrefl (S:ℝ)) e.2
    rw [damped_now,A2.test_zero _ _ hn,A2.test_zero _ _ hn,sub_self,sub_self]
  rw [past_test O 0 φ x h,past_test O d φ x h]
  simp [damped,damp]

theorem test_resolve (O : Option (ℝ × ℝ)) (hS : S ≤ T) (hd : 0 ≤ d) (hφ : BTest φ) :
    let e := endpoint (physical O) S φ
    let ψ := damped d S e
    e = fun x => ψ x + d * adj (kernel O) T 0 ψ x := by
  dsimp only
  funext x
  have ha := A2.test_reverse (A2.physical_single O T hd) hd hS hφ (liftPoint x)
  rw [back_pull O T 0 (A2.test_bt _ hd _ hφ)] at ha
  have he : adj (kernel O) T 0 (fun z => A2.test (physical O) d S φ (liftPoint z)) x =
      adj (kernel O) T 0 (damped d S (endpoint (physical O) S φ)) x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := Ioc 0 T ×ˢ (univ : Set ℝ))
      (skip_time S)] with z hz
    rw [past_test O d φ z hz]
  rw [he] at ha
  linarith only [ha,test_delta O d S φ x]

end Unified.Theory11.Signed43
