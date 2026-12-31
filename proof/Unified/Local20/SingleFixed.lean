import Unified.Local20.SingleState

/-! Banach iteration on the closed predictable subspace. No measurability
of a choice of stochastic-integral versions as a function of the input
is required. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {η : ℝ} {H V : ℝ≥0 → Ω → ℝ → ℝ}

def cost (P : Measure Ω) (Y : Ω → Hilbert) := ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂P

theorem rep_fin {X : Lp Hilbert 2 P} (hx : Represents P η X H) : energy P η H ≠ ∞ := by
  rw [← rep_energy hx]
  finiteness

theorem diff_cost {x y : Lp Hilbert 2 P} {X Y : Ω → Hilbert}
    (hx : x =ᵐ[P] X) (hy : y =ᵐ[P] Y) : ‖x-y‖ₑ ^ 2 = cost P (X-Y) := by
  rw [Lp.eNorm_def,sq_norm (Lp.aestronglyMeasurable _)]
  apply lintegral_congr_ae
  filter_upwards [Lp.coeFn_sub x y,hx,hy] with ω hd h k
  rw [hd,Pi.sub_apply,h,k,Pi.sub_apply]

theorem fixed (K : (ℝ≥0 → Ω → ℝ → ℝ) → (Ω → Hilbert) → Prop)
    (step : ∀ H, PredictableField F H → energy P η H ≠ ∞ →
      ∃ Y, K H Y ∧ Known F Y ∧ MemLp Y 2 P)
    (half : ∀ H V, PredictableField F H → PredictableField F V →
      energy P η H ≠ ∞ → energy P η V ≠ ∞ → energy P η (H-V) ≠ ∞ →
      ∀ X Y, K H X → K V Y →
        cost P (X-Y) ≤ ENNReal.ofReal (1/4) * energy P η (H-V)) :
    ∃ H Y, PredictableField F H ∧ energy P η H ≠ ∞ ∧ K H Y ∧ Represents P η Y H := by
  have repr (x : Space P F η) : ∃ H, PredictableField F H ∧ Represents P η x.val H := x.property
  choose H p h using repr
  choose Y k obs hi using fun x => step (H x) (p x) (rep_fin (h x))
  let Z := fun x => (hi x).toLp (Y x)
  have hz (x) : Z x =ᵐ[P] Y x := (hi x).coeFn_toLp
  have hmem (x) : Z x ∈ Space P F η := by
    obtain ⟨V,pv,hv⟩ := read (obs x) η P
    refine ⟨V,pv,?_⟩
    filter_upwards [hz x,hv] with ω hw he
    rw [hw]
    exact he
  let f : Space P F η → Space P F η := fun x => ⟨Z x,hmem x⟩
  have hf : ContractingWith (1/2) f := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hdiff := rep_sub (h x) (h y)
    have ht := half _ _ (p x) (p y) (rep_fin (h x)) (rep_fin (h y))
      (rep_fin hdiff) _ _ (k x) (k y)
    rw [← diff_cost (hz x) (hz y),← rep_energy hdiff] at ht
    have hr := ENNReal.toReal_mono (by finiteness) ht
    rw [ENNReal.toReal_pow,toReal_eNorm,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_pow,toReal_eNorm] at hr
    change dist (Z x) (Z y) ≤ _ * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    apply le_of_sq_le_sq _ (by positivity)
    linarith
  let : CompleteSpace (Space P F η) := (closed P F η).completeSpace_coe
  let : Nonempty (Space P F η) := ⟨⟨0,zero_mem P F η⟩⟩
  let x := ContractingWith.fixedPoint f hf
  have hfix : Z x = x.val := congrArg Subtype.val (show f x = x from hf.fixedPoint_isFixedPt)
  have hout := hz x
  rw [hfix] at hout
  refine ⟨H x,Y x,p x,rep_fin (h x),k x,?_⟩
  filter_upwards [hout,h x] with ω hw he
  rw [← hw]
  exact he

end Unified.Local20.Single
