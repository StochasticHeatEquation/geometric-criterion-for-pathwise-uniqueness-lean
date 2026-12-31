import L44.FlowSpace

/-! Bounded inputs yield finite energy predictable versions on both
physical domains. The only remaining comparison input is the order of
finite noise bands, with no terminal-limit hypothesis. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}
    (A : Heat) (K : ℝ × ℝ → ℝ → ℝ) (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] Theory10.Window.slab K T (s,y))

open Unified.Theory10.Window (slab slab_meas lag)
open Unified.Theory11.BandClosure



def duration (K : ℝ × ℝ → ℝ → ℝ) (q : Emission Ω) (ω : Ω) (p : ℝ × ℝ) :=
  ∫ z, q (ω,z) * K (lag z p.1) p.2 ∂box p.1.toNNReal univ

omit m in
theorem energy_of_rep {T : ℝ≥0} {g : ℝ × ℝ → ℝ} {Z : Space} {C : ℝ}
    (he : g =ᵐ[Clock.spaceTime T] ⇑Z) (hb : ‖Z‖ ≤ C) :
    LinearInputs16.cost T 0 g ≤ ENNReal.ofReal C ^ 2 := by
  rw [LinearInputs16.cost_congr he 0]
  simp only [LinearInputs16.cost,LinearInputs16.w,zero_div,neg_zero,zero_mul,Real.exp_zero,one_mul]
  have hm : Clock.spaceTime T ≤ volume := by rw [spaceTime_eq]; exact Measure.restrict_le_self
  rw [← lp_sq ((Lp.memLp Z).aestronglyMeasurable.mono_measure hm)]
  apply pow_le_pow_left₀ zero_le
  refine (eLpNorm_mono_measure _ hm).trans ?_
  rw [← Lp.eNorm_def,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hb

include hk ha in
theorem bounded_flow {k : ℕ} (hx : Measurable[F 0] ξ) (hq : Density F P T q)
    (h : Limited P T k ξ q) :
    InputSquare F P T (initial K ξ + duration K q) := by
  let R := noneInserted F
  obtain ⟨f,hf,he⟩ := averaged_pred hk hq
  let g := Theory11.BandClosure.forcing R K ξ
  have hp : PredictableField F g := forcing_pred R K hk hx
  let z := fun t ω x => g t ω x + f t ω x
  have hg (ω : Ω) : slice g ω =ᵐ[Clock.spaceTime T] initial K ξ ω := by
    refine (forcing_eq R K ξ T ω).trans ?_
    filter_upwards with p
    simp [data,beforeInput,Finset.univ_eq_empty]
  refine ⟨z,Measurable.add hp hf,?_,?_⟩
  · let C := heatNorm T * (k:ℝ) + heatNorm T * (k:ℝ)
    have h0 : (∫⁻ _ : Ω, ENNReal.ofReal C ^ 2 ∂P) ≠ ∞ := by simp
    refine ne_top_of_le_ne_top h0 (lintegral_mono_ae ?_)
    filter_upwards [he,sourceVector_rep A K hk ha hq,h.2.2.2] with ω h1 h2 h3
    let X := output A R ξ T ω
    let Y := sourceVector A T q ω
    have hx' : slice g ω =ᵐ[Clock.spaceTime T] ⇑X :=
      (forcing_eq R K ξ T ω).trans (output_eq A R K hk ha ξ T ω).symm
    have hy' : slice f ω =ᵐ[Clock.spaceTime T] ⇑Y := h1.trans h2.symm
    have hd : Clock.spaceTime T ≤ volume := by rw [spaceTime_eq]; exact Measure.restrict_le_self
    have hxy : slice z ω =ᵐ[Clock.spaceTime T] ⇑(X+Y) :=
      (hx'.add hy').trans (ae_mono hd (Lp.coeFn_add X Y).symm)
    apply energy_of_rep hxy
    refine (norm_add_le _ _).trans (add_le_add ?_ (sourceVector_norm A h3))
    have hX := output_norm A R ξ T ω
    simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hX
    exact hX.trans (mul_le_mul_of_nonneg_left (h.1 ω) (by unfold heatNorm; positivity))
  filter_upwards [he] with ω hω
  exact (hg ω).add (hω.trans (averaged_eq K T q ω))

theorem bounded_flows (I : ℝ × ℝ) (T : ℝ≥0) : BoundedFlows F P I T := by
  intro ξ ν q r d k hx hy
  let V := openInterval I
  refine ⟨bounded_flow (killed V) _ (V.density_meas Wiener) (killed_atom V) d.x d.left hx,?_⟩
  have h := bounded_flow freeHeat freeK free_meas free_atom d.y d.right hy
  have eq : duration freeK r = sourceFlow r := by
    funext ω p
    apply integral_congr_ae
    filter_upwards with z
    simp only [freeK,lag]
    rw [← neg_sub p.2 z.2,heatKernel_neg]
  rw [eq] at h
  exact h

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hc in
theorem density_limits (data : PairData F P I T ξ ν q r) :
    Limits D I T U c ξ ν q r :=
  limits_of_flows D hu hb hc data (bounded_flows I T)

include hu hb hc in
theorem all_caps (data : PairData F P I T ξ ν q r) :
    ∃ K H, Chain D (stableHeat (some I)) T U c
        ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q) K ∧
      Chain D freeHeat T U c (startFlow ν + sourceFlow r) H ∧
      BandLimits D (stableHeat (some I)) T U c
        ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q) K ∧
      BandLimits D freeHeat T U c (startFlow ν + sourceFlow r) H := by
  obtain ⟨⟨X⟩,⟨Y⟩⟩ := budgets data (bounded_flows I T)
  obtain ⟨_,K,hk,ck⟩ := chain_budget D hu hb hc (stable_heat_restricts (some I)) X
  obtain ⟨_,H,hh,ch⟩ := chain_budget D hu hb hc free_heat_restricts Y
  exact ⟨K,H,ck,ch,hk,hh⟩

end Unified.DotTakeover.L44
