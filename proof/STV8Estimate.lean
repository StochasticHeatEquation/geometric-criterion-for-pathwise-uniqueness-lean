import STV8Entry
import DS5PhysicalGrowth
/-! The literal ordered-growth statement supplies the deterministic
hypothesis required by L17 and the L15 finite trials. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Paths.Process Ω} {J : ℕ} {H R d α γ c C ρ : ℝ}

theorem physical_tube
    (he : 1 - (1:ℝ)/4 ≤ (Bias.law P (ratio X Y d) 2).real (physicalTube X Y J H R)) :
    DS5.Ordered.PhysicalTube P X Y d J H R := by
  have hj : s J ≤ 1 := (s_anti (Nat.zero_le J)).trans_eq (by norm_num [s])
  have hl : ((last J):ℝ) = 1 - s J := Real.coe_toNNReal _ (sub_nonneg.mpr hj)
  have ht : physicalTube X Y J H R = {w | ∀ t : ℝ≥0, t ≤ last J →
      R⁻¹ * (s J + (t:ℝ))^H ≤ DS5.Ordered.gapMass X Y t w ∧
      DS5.Ordered.gapMass X Y t w ≤ R} := by
    ext w
    constructor
    · intro hw t le
      have hh := hw (t:ℝ) ⟨t.coe_nonneg,(NNReal.coe_le_coe.mpr le).trans_eq hl⟩
      rw [Real.toNNReal_coe] at hh
      exact hh
    · intro hw t le
      have e := Real.coe_toNNReal t le.1
      have hh := hw t.toNNReal (NNReal.coe_le_coe.mp (e.trans_le (le.2.trans_eq hl.symm)))
      rw [e] at hh
      exact hh
  rw [ht,show 1-(1:ℝ)/4 = 3/4 by norm_num] at he
  exact he

/-- Allows coincident start constants and does not require c ≤ C. -/
theorem original_estimate (ha : RootAux.Admissible α γ) (hρ : ReturnExponent.{z} α γ ρ)
    (hstrict : scaling α γ + ρ < 1) (hc : 0 < c) (hC : 0 < C)
    (hH : scaling α γ + 1/2 < H) (hg : OrderedGrowth.{0,z} α γ ρ) :
    DS5.Ordered.PhysicalGrowth (α:=α)
      (fun reg γ x y d J H R => ∀ (S : G23.JointLaw.Space.{0})
        (D : ClockRoot.Driver S.P S.ℱ α) (X Y : Paths.Process S.Ω) (u v : Paths.Field S.Ω),
        SchemePath D reg.scheme γ x X u → SchemePath D reg.scheme γ y Y v →
          DS5.Ordered.Ordered S.P X Y → DS5.Ordered.PhysicalTube S.P X Y d J H R)
      γ c C (scaling α γ) H := by
  have hp : 0 < min c C := lt_min hc hC
  obtain ⟨R,hR,hJ⟩ := hg ha hρ hstrict (min c C/2) C H (1/4) (by positivity)
    (by linarith [min_le_right c C]) hH (by norm_num)
  obtain ⟨η,hη,level⟩ := dyadic_threshold hJ
  refine ⟨R,η,hR,hη,?_⟩
  intro J hj
  obtain ⟨ξ₀,r,hξ₀,_,run⟩ := level J hj
  refine ⟨ξ₀,max r 1,hξ₀,lt_max_of_lt_right zero_lt_one,?_⟩
  intro b hξ hU x y d π hs S D X Y u v hx hy ho
  have hU' : Icc (-r) r ⊆ b.A :=
    (Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _)).trans hU
  have start : admissibleStart (min c C/2) C (scaling α γ) J x y d π := by
    obtain ⟨hd,hπ,he,lb,rest⟩ := hs
    refine ⟨hd,hπ,he,?_,rest⟩
    exact (mul_le_mul_of_nonneg_right (by linarith [min_le_left c C] : min c C/2 ≤ c)
      (Real.rpow_nonneg (s_pos J).le _)).trans lb
  exact physical_tube (run D b x y X Y u v d π hξ hU' hx hy
    (ho.mono fun _ hw t _ => hw t) start).2

theorem white_estimate (ha : RootAux.Admissible 2 γ)
    (hρ : ReturnExponent.{z} 2 γ ρ) (hstrict : scaling 2 γ + ρ < 1)
    (hc : 0 < c) (hC : 0 < C) (hH : scaling 2 γ + 1/2 < H)
    (hg : OrderedGrowth.{0,z} 2 γ ρ) :
    DS5.Ordered.PhysicalGrowth DS5.Ordered.WhiteEstimate γ c C (scaling 2 γ) H := by
  obtain ⟨R,η,hR,hη,use⟩ := original_estimate ha hρ hstrict hc hC hH hg
  refine ⟨R,η,hR,hη,?_⟩
  intro J hj
  obtain ⟨ξ,r,hξ,hr,run⟩ := use J hj
  refine ⟨ξ,r,hξ,hr,?_⟩
  intro b hξ₀ sub x y d π hs S W X Y u v hx hy ho
  exact run b hξ₀ sub x y d π hs S (.white W) X Y u v hx hy ho

theorem marked_estimate (j : Stable.Index) (ha : RootAux.Admissible j.val γ)
    (hρ : ReturnExponent.{z} j.val γ ρ) (hstrict : scaling j.val γ + ρ < 1)
    (hc : 0 < c) (hC : 0 < C) (hH : scaling j.val γ + 1/2 < H)
    (hg : OrderedGrowth.{0,z} j.val γ ρ) :
    DS5.Ordered.PhysicalGrowth (DS5.Ordered.MarkEstimate j) γ c C (scaling j.val γ) H := by
  obtain ⟨R,η,hR,hη,use⟩ := original_estimate ha hρ hstrict hc hC hH hg
  refine ⟨R,η,hR,hη,?_⟩
  intro J hj
  obtain ⟨ξ,r,hξ,hr,run⟩ := use J hj
  refine ⟨ξ,r,hξ,hr,?_⟩
  intro b hξ₀ sub x y d π hs S W X Y u v hx hy ho
  exact run b hξ₀ sub x y d π hs S (.marked W) X Y u v hx hy ho

end DS5.Success.V8
#print axioms DS5.Success.V8.white_estimate
#print axioms DS5.Success.V8.marked_estimate
