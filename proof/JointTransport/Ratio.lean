import JointTransport.Martingale

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology ProbabilityTheory
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical

universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L ρ t : ℝ} {Φ : FM → ℝ}

def ratio (Φ : FM → ℝ) (w : Pair.{v} i γ L) := Φ w.μ / Φ w.ν

def loss (Φ : FM → ℝ) (k ρ t : ℝ) (w : Pair.{v} i γ L) :=
  deficit w.P (mart Φ k ρ w.X t) (mart Φ k ρ w.U t) (Φ w.μ) (Φ w.ν)

def error (Φ : FM → ℝ) (k s : ℝ) (w : Pair.{v} i γ L) :=
  ∫ a, |value Φ k w.X s a - ratio Φ w * value Φ k w.U s a| ∂w.P

theorem rigid_martingale_pair_gap (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1) (w : Pair.{v} i γ L) :
    let k := powerIndex (orderedAlpha i) γ
    let c := ratio Φ w
    let D := loss Φ k ρ t w
    0 ≤ D ∧
    (∫ a, (Real.sqrt (mart Φ k ρ w.X t a) -
      Real.sqrt c * Real.sqrt (mart Φ k ρ w.U t a))^2 ∂w.P) = 2 * Real.sqrt c * D ∧
    ∀ s ∈ Icc (0:ℝ) t, (error Φ k s w)^2 ≤
      8 * Φ w.μ * Real.sqrt c * D := by
  let k := powerIndex (orderedAlpha i) γ
  let c := ratio Φ w
  have z := actual_scaling (ordered_actual.{v} hg)
  obtain ⟨l,r⟩ := marginals hg w.common
  obtain ⟨a,ha,low⟩ := e.box L hl
  have pm := ha.trans_le (low w.μ w.left)
  have pn := ha.trans_le (low w.ν w.right)
  obtain ⟨ix,ax⟩ := zoom_mean e l ht pm
  obtain ⟨iy,ay⟩ := zoom_mean e r ht pn
  have nn (X : Paths.Process w.Ω) (x : w.Ω) : 0 ≤ mart Φ k ρ X t x :=
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) (e.weight _).1
  obtain ⟨nonneg,gap,bound⟩ := terminal_gap ix iy (nn w.X) (nn w.U) ax ay pm pn
  refine ⟨nonneg,gap,fun s hs => ?_⟩
  have sub := earlier_gap ix iy c (zoom_conditional e z l ht hs ix)
    (zoom_conditional e z r ht hs iy)
  have ps : 0 < 1-s := by linarith [hs.2,ht.2]
  have pq := Real.rpow_pos_of_pos ps ρ
  have eq : error Φ k s w = (1-s)^ρ *
      ∫ a, |mart Φ k ρ w.X s a - c * mart Φ k ρ w.U s a| ∂w.P := by
    unfold error
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only
    rw [← abs_of_pos pq,← abs_mul]
    unfold mart
    rw [Real.rpow_neg ps.le]
    congr 1
    dsimp only [c]
    field_simp
  apply le_trans _ bound
  apply pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _)
  rw [eq]
  exact (mul_le_of_le_one_left (integral_nonneg fun _ => abs_nonneg _)
    (Real.rpow_le_one ps.le (sub_le_self _ hs.1) e.rho.1.le)).trans sub

/-- Uniform on the whole closed time interval, so any positive lower
endpoint in the absorbed identity may be chosen after extraction. -/
def uniformError (Φ : FM → ℝ) (k t : ℝ) (w : ℕ → Pair.{v} i γ L) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s ∈ Icc (0:ℝ) t, error Φ k s (w n) < ε

theorem ratio_bounds (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (hl : 0 < L) :
    ∃ b : ℝ, 0 < b ∧ ∀ w : Pair.{v} i γ L, ratio Φ w ∈ Icc b b⁻¹ := by
  obtain ⟨a,ha,low⟩ := e.box L hl
  have hu := Real.rpow_pos_of_pos hl (1/4:ℝ)
  refine ⟨a / L^(1/4:ℝ),div_pos ha hu,fun w => ?_⟩
  have pm := low w.μ w.left
  have pn := low w.ν w.right
  constructor
  · exact div_le_div₀ (ha.trans_le pm).le pm (ha.trans_le pn) (box_upper e w.right)
  · rw [inv_div]
    exact div_le_div₀ hu.le (box_upper e w.left) ha pn

theorem rigid_martingale_pair_subsequence (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1) (w : ℕ → Pair.{v} i γ L)
    (hd : Tendsto (fun n => loss Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0)) :
    ∃ (c : ℝ) (j : ℕ → ℕ), 0 < c ∧ StrictMono j ∧
      Tendsto (fun n => ratio Φ (w (j n))) atTop (𝓝 c) ∧
      uniformError Φ (powerIndex (orderedAlpha i) γ) t (w ∘ j) := by
  let k := powerIndex (orderedAlpha i) γ
  obtain ⟨b,hb,bd⟩ := ratio_bounds hg e hl
  obtain ⟨c,hc,j,hj,lim⟩ := isCompact_Icc.tendsto_subseq (x:=fun n => ratio Φ (w n)) (fun n => bd (w n))
  refine ⟨c,j,hb.trans_le hc.1,hj,lim,?_⟩
  intro ε he
  have conv : Tendsto (fun n => 8 * L^(1/4:ℝ) * Real.sqrt (ratio Φ (w (j n))) *
      loss Φ k ρ t (w (j n))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=8 * L^(1/4:ℝ))).mul
      ((Real.continuous_sqrt.tendsto c).comp lim)
    simpa only [Function.comp_def,mul_zero] using h.mul (hd.comp hj.tendsto_atTop)
  filter_upwards [conv.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))] with n hn
  intro s hs
  obtain ⟨p,_,a⟩ := rigid_martingale_pair_gap hg e hl ht (w (j n))
  have upper := box_upper e (w (j n)).left
  have h : (error Φ k s (w (j n)))^2 < ε^2 :=
    lt_of_le_of_lt ((a s hs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left upper (by norm_num : (0:ℝ) ≤ 8))
        (Real.sqrt_nonneg _)) p)) hn
  change error Φ k s (w (j n)) < ε
  nlinarith only [h,he]

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.rigid_martingale_pair_gap
#print axioms Unified.JointTransport.Rigidity.rigid_martingale_pair_gap
#check @Unified.JointTransport.Rigidity.ratio_bounds
#print axioms Unified.JointTransport.Rigidity.ratio_bounds
#check @Unified.JointTransport.Rigidity.rigid_martingale_pair_subsequence
#print axioms Unified.JointTransport.Rigidity.rigid_martingale_pair_subsequence
