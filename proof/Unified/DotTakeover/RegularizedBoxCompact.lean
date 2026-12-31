import Unified.DotTakeover.RegularizedBoxCoupling
import Mathlib.MeasureTheory.Measure.Prokhorov

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.RegularizedBox
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw)
open ClosedWindow (terminal WhiteTerminalLimit MarkedTerminalLimit WhitePowerTerminal MarkedPowerTerminal)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
local instance : PseudoMetrizableSpace (FiniteMeasure ℝ) := SHEUnified.R2B.read_inducing.pseudoMetrizableSpace

def supportBox (L M : ℝ) : Set FM :=
  {μ | μ ∈ box L ∧ μ (Icc (-M) M)ᶜ = 0}

theorem box_closed (L : ℝ) : IsClosed (box L) :=
  (isClosed_le continuous_const (ClosedWindow.heat_fixed_center 1 0 zero_lt_one)).inter
    (isClosed_le (ClosedWindow.heat_fixed_center 128 0 (by norm_num)) continuous_const)

theorem support_mass {M L : ℝ} (hM : 0 < M) {μ : FM} (hμ : μ ∈ supportBox L M) :
    (μ.mass : ℝ) ≤ L/heatKernel 128 M := by
  have hY : Y μ ≤ L := hμ.1.2
  have hS : ∀ᵐ y ∂μ.toMeasure, y ∈ Icc (-M) M :=
    ae_iff.mpr ((FiniteMeasure.null_iff_toMeasure_null _ _).mp hμ.2)
  have h : ∀ᵐ y ∂μ.toMeasure, heatKernel 128 M ≤ heatKernel 128 (0-y) := by
    filter_upwards [hS] with y hy
    have ha : |y| ≤ M := abs_le.mpr hy
    have hsq := pow_le_pow_left₀ (abs_nonneg y) ha 2
    rw [sq_abs] at hsq
    rw [zero_sub,heatKernel_neg,heatKernel,if_pos (by norm_num : (0:ℝ)<128),heatKernel,
      if_pos (by norm_num : (0:ℝ)<128)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))) (by positivity)
  have he := integral_mono_ae (integrable_const (heatKernel 128 M))
    (HeatStart.slice_integrable μ (by norm_num : (0:ℝ)<128) 0) h
  rw [integral_const,Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal,smul_eq_mul] at he
  exact (le_div_iff₀ (heatKernel_pos (by norm_num) M)).mpr (he.trans hY)

theorem supportBox_compact {L M : ℝ} (hM : 0 < M) : IsCompact (supportBox L M) := by
  let cap := (L/heatKernel 128 M).toNNReal
  let K := {μ : FM | μ.mass ≤ cap ∧ μ (Icc (-M) M)ᶜ = 0}
  have hK : IsCompact K := isCompact_setOfPred_finiteMeasure_le_of_isCompact cap isCompact_Icc
  have he : supportBox L M = K ∩ box L := by
    ext μ
    constructor
    · intro h
      exact ⟨⟨by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal (support_mass hM h),h.2⟩,h.1⟩
    · intro h
      exact ⟨h.2,h.1.2⟩
  rw [he]
  exact hK.inter_right (box_closed _)

def WhitePowerEntry (γ b k L ε r : ℝ) : Prop :=
  ∀ μ ∈ box (2*L), ∀ Q : ProbabilityMeasure FM, WhitePowerTerminal γ (1-b).toNNReal μ Q →
    ENNReal.ofReal (8*b^r) ≤ Q.toMeasure (entryAt b k L ε)

def MarkedPowerEntry (δ : Stable.Index) (γ b k L ε r : ℝ) : Prop :=
  ∀ μ ∈ box (2*L), ∀ Q : ProbabilityMeasure FM, MarkedPowerTerminal δ γ (1-b).toNNReal μ Q →
    ENNReal.ofReal (8*b^r) ≤ Q.toMeasure (entryAt b k L ε)

/-- Direct compact-start application of the original regularization-limit
terminal projection, for the precise open entry event. No box-return estimate
is assumed or counted here. -/
theorem white_compact_entry_from_terminal {γ b k L ε r M : ℝ}
    (hb : b ∈ Ioo (0:ℝ) 1) (hM : 0 < M)
    (power : WhitePowerEntry γ b k L ε r) (limit : WhiteTerminalLimit γ (1-b).toNNReal) :
    ∃ ξ0 : ℝ, 0 < ξ0 ∧ ∀ f : Fixed 2, f.ξ ≤ ξ0 →
      ∀ μ ∈ supportBox (2*L) M, ∀ Q : ProbabilityMeasure (Joint WhiteData), WhiteLaw.{0} f.regular γ μ Q →
      ENNReal.ofReal (6*b^r) ≤ (terminal (1-b).toNNReal Q).toMeasure (entryAt b k L ε) := by
  classical
  by_contra! fail
  have hfail (n : ℕ) := fail (1/((n:ℝ)+1)) (by positivity)
  choose f hf μ hμ Q hQ hbad using hfail
  have hξ : Tendsto (fun n => (f n).ξ) atTop (𝓝 0) :=
    squeeze_zero (fun n => (f n).pos.le) hf (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  obtain ⟨m,hm,ψ,hψ,hμlim⟩ := (supportBox_compact hM).isSeqCompact hμ
  obtain ⟨φ,R,hφ,hR,hlim⟩ := limit (f ∘ ψ) (hξ.comp hψ.tendsto_atTop) (μ ∘ ψ) m hμlim
    (Q ∘ ψ) (fun i => hQ (ψ i))
  have hlo := (power m hm.1 R hR).trans
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim (entryAt_open hb.1 k L ε))
  have hup : liminf (fun i => (terminal (1-b).toNNReal (Q (ψ (φ i)))).toMeasure (entryAt b k L ε)) atTop ≤ ENNReal.ofReal (6*b^r) :=
    (liminf_le_limsup (f:=atTop) (u:=fun i => (terminal (1-b).toNNReal (Q (ψ (φ i)))).toMeasure (entryAt b k L ε))).trans
      (limsup_le_of_le (h:=Eventually.of_forall (fun i => (hbad (ψ (φ i))).le)))
  have hlt : ENNReal.ofReal (6*b^r) < ENNReal.ofReal (8*b^r) :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) (Real.rpow_pos_of_pos hb.1 _))).mpr (mul_lt_mul_of_pos_right (by norm_num) (Real.rpow_pos_of_pos hb.1 _))
  exact (not_le_of_gt hlt) (hlo.trans hup)

theorem marked_compact_entry_from_terminal (δ : Stable.Index) {γ b k L ε r M : ℝ}
    (hb : b ∈ Ioo (0:ℝ) 1) (hM : 0 < M)
    (power : MarkedPowerEntry δ γ b k L ε r) (limit : MarkedTerminalLimit δ γ (1-b).toNNReal) :
    ∃ ξ0 R0 : ℝ, 0 < ξ0 ∧ 0 < R0 ∧ ∀ f : Fixed δ.val, f.ξ ≤ ξ0 → Icc (-R0) R0 ⊆ f.A →
      ∀ μ ∈ supportBox (2*L) M, ∀ Q : ProbabilityMeasure (Joint MarkedData), MarkedLaw.{0} (α:=δ) f.regular γ μ Q →
      ENNReal.ofReal (6*b^r) ≤ (terminal (1-b).toNNReal Q).toMeasure (entryAt b k L ε) := by
  classical
  by_contra! fail
  have hfail (n : ℕ) := fail (1/((n:ℝ)+1)) ((n:ℝ)+1) (by positivity) (by positivity)
  choose f hf hA μ hμ Q hQ hbad using hfail
  have hξ : Tendsto (fun n => (f n).ξ) atTop (𝓝 0) :=
    squeeze_zero (fun n => (f n).pos.le) hf (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have exhaust (l r : ℝ) : ∀ᶠ n : ℕ in atTop, Icc l r ⊆ (f n).A := by
    obtain ⟨N,hN⟩ := exists_nat_ge (max (-l) r)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnr : (N:ℝ) ≤ n := by exact_mod_cast hn
    exact (Icc_subset_Icc (by linarith [le_max_left (-l) r]) (by linarith [le_max_right (-l) r])).trans (hA n)
  obtain ⟨m,hm,ψ,hψ,hμlim⟩ := (supportBox_compact hM).isSeqCompact hμ
  obtain ⟨φ,R,hφ,hR,hlim⟩ := limit (f ∘ ψ) (hξ.comp hψ.tendsto_atTop)
    (fun l r => hψ.tendsto_atTop.eventually (exhaust l r)) (μ ∘ ψ) m hμlim (Q ∘ ψ) (fun i => hQ (ψ i))
  have hlo := (power m hm.1 R hR).trans
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim (entryAt_open hb.1 k L ε))
  have hup : liminf (fun i => (terminal (1-b).toNNReal (Q (ψ (φ i)))).toMeasure (entryAt b k L ε)) atTop ≤ ENNReal.ofReal (6*b^r) :=
    (liminf_le_limsup (f:=atTop) (u:=fun i => (terminal (1-b).toNNReal (Q (ψ (φ i)))).toMeasure (entryAt b k L ε))).trans
      (limsup_le_of_le (h:=Eventually.of_forall (fun i => (hbad (ψ (φ i))).le)))
  have hlt : ENNReal.ofReal (6*b^r) < ENNReal.ofReal (8*b^r) :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) (Real.rpow_pos_of_pos hb.1 _))).mpr (mul_lt_mul_of_pos_right (by norm_num) (Real.rpow_pos_of_pos hb.1 _))
  exact (not_le_of_gt hlt) (hlo.trans hup)

end Unified.DotTakeover.RegularizedBox
#print axioms Unified.DotTakeover.RegularizedBox.supportBox_compact
#print axioms Unified.DotTakeover.RegularizedBox.white_compact_entry_from_terminal
#print axioms Unified.DotTakeover.RegularizedBox.marked_compact_entry_from_terminal
