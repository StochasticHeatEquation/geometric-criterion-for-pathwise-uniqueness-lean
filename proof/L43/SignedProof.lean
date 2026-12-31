import L43.SignedDual

/-! Signed space-time equations and all deterministic terminal readings,
including insertions at zero and simultaneous batches. -/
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

theorem equal_strip {u v : Test} (hu : Integrable u (box T univ)) (hv : Integrable v (box T univ))
    (h : ∀ e : Test, BTest e → (∫ z, u z * e z ∂box T univ) = ∫ z, v z * e z ∂box T univ) :
    u =ᵐ[box T univ] v := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · exact fun _ _ _ => hu.integrableOn
  · exact fun _ _ _ => hv.integrableOn
  intro s hs _
  let e := s.indicator (fun _ : ST => (1:ℝ))
  have ht : BTest e := by
    refine ⟨measurable_const.indicator hs,1,fun p => ?_⟩
    by_cases h : p ∈ s <;> simp [e,h]
  have he (w : Test) : (∫ p, w p * e p ∂box T univ) = ∫ p in s, w p ∂box T univ := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ s <;> simp [e,hp]
  rw [← he,← he]
  exact h e ht

theorem path_actual (O : Option (ℝ × ℝ)) (T : ℝ≥0) (hd : 0 < d) (g : Test)
    (hk : Rows (box T univ) θ (spread (kernel O) 0))
    (hk' : Rows (box T univ) θ' (spread (kernel O) d))
    (hr : RingBound (endpoint (physical O))) :
    PathIdentity (kernel O) (endpoint (physical O)) T d g := by
  intro η μ hμ f j w hf hg hj hw he
  let k := fun z => d * w z - j z
  have hi : Integrable k (box T univ) := (hw.const_mul d).sub hj
  constructor
  · have ha := origin_int η hk' hf hg
    have hb : Integrable (act (box T univ) (spread (kernel O) d) k) (box T univ) :=
      (hk'.prod hi).integral_prod_right
    apply equal_strip hw (show Integrable (fun z => birthTotal η T μ f g (kernel O) d z +
      act (box T univ) (spread (kernel O) d) k z) (box T univ) from ha.add hb)
    intro e htest
    simp only [add_mul]
    rw [integral_add (bt_int ha htest) (bt_int hb htest),dual_origin η hk' hf hg htest,
      dual_column hk' (y := fun x => x) measurable_id hi htest,weak_raw η hk hf hg hj he htest]
    have hx := adj_bt O T hd.le htest
    exact signed_shift η hk hf hg hj hw he hx (adj_bt O T le_rfl hx)
      (adj_resolve O T hd.le htest)
  intro S hS E hE
  obtain ⟨hm,hb⟩ := hr S E hE
  have hx : BTest (damped d S (endpoint (physical O) S (oneSet E))) :=
    ⟨damped_meas d S hm,1,damped_bound hd.le S hb⟩
  exact signed_shift η hk hf hg hj hw he hx (adj_bt O T le_rfl hx)
    (test_resolve O hS hd.le (one_test (ring_meas hE)))

theorem identity_pair (I : ℝ × ℝ) (T : ℝ≥0) : IdentityPair I T := by
  constructor
  · intro d hd
    obtain ⟨θ,h⟩ := raw_killed_rows (openInterval I) T
    exact path_actual (some I) T hd 0 h (spread_killed (openInterval I) hd T)
      fun S _ hE => ⟨(ring_tests I S hE).fm,(ring_tests I S hE).fb⟩
  intro d hd
  obtain ⟨θ,h⟩ := raw_rows T
  exact path_actual none T hd 0 h (spread_free hd T)
    fun S _ hE => ⟨(ring_tests I S hE).gm,(ring_tests I S hE).gb⟩

end Unified.Theory11.Signed43

#print axioms Unified.Theory11.Signed43.identity_pair
