import DotLocalizedBudget

/-! Select constants before choosing any test, start, noise realization or regularization. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

/-- The coefficients U,B,D,c are supplied by the two coarse bounds,
K,a by the short-time estimate. U is allowed to depend on H and C. -/
structure Data where
  γ : ℝ
  hg : 0 ≤ γ
  hg' : γ < 1
  H : ℝ
  C : ℝ
  hC : 0 ≤ C
  B : ℝ
  hH : horizon B γ ≤ H
  U : ℝ
  hu : 0 ≤ U
  D : ℝ
  hd : 0 ≤ D
  c : ℝ
  hc : 0 < c
  K : ℝ
  hk : 0 ≤ K
  a : ℝ

structure Tuning (d : Data) where
  N : ℕ
  hn : d.a ≤ N
  R : ℝ
  hr : 8 ≤ R
  A : ℝ
  ha : 1 ≤ A
  m : ℝ
  hm : 0 < m
  ε : ℝ≥0
  he : 0 < ε
  lower : 2*m ≤ Real.exp (-budget d.U d.B d.H R)
  upper : highCost d.D d.c d.γ A ≤ m/2
  cost : (ε:ℝ)*(stretch d.H*d.C) ≤ m
  penalty : (ε:ℝ)*heatKernel 2 0 ≤ 1/(8*A)
  half : ratio (8^N) R ≤ 1/2
  small : 2*(2*d.K)*ratio (8^N) R ≤ 1/(8*A)

theorem choose_penalty {M A S : ℝ} (hm : 0 < M) (ha : 0 < A) (hs : 0 ≤ S) :
    ∃ ε : ℝ≥0, 0 < ε ∧ (ε:ℝ)*S ≤ M ∧ (ε:ℝ)*heatKernel 2 0 ≤ 1/(8*A) := by
  have hp := heatKernel_pos (by norm_num : (0:ℝ)<2) 0
  let e := min (M/(S+1)) ((1/(8*A))/heatKernel 2 0)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  refine ⟨⟨e,he.le⟩,NNReal.coe_pos.mp he,?_,?_⟩
  · have hh : e*(S+1) ≤ M := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    change e*S ≤ M
    linarith only [he,hh]
  · exact (le_div_iff₀ hp).mp (min_le_right _ _)

theorem tuning_exists (d : Data) : Nonempty (Tuning d) := by
  obtain ⟨N,hN⟩ := exists_nat_gt d.a
  let L := (8:ℝ)^N
  let R := max (max 8 (7168/(1-d.γ)))
    (max ((2*d.U + Real.log (4*(d.D+1)))/d.c) (max (2*L) (32*d.K*L)))
  have hr : 8 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hu : 7168/(1-d.γ) ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hh : (2*d.U + Real.log (4*(d.D+1)))/d.c ≤ R :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hv : max (2*L) (32*d.K*L) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hR,hcost⟩ := budget_le d.hH d.hg' d.hg d.hu d.hd d.hc hr hu hh
  obtain ⟨half,small⟩ := ratio_bounds hr ((le_max_left _ _).trans hv)
    ((le_max_right _ _).trans hv) hR
  let m := Real.exp (-budget d.U d.B d.H R) / 2
  have hm : 0 < m := by unfold m; positivity
  have ha : 1 ≤ Real.exp (R^2/3584) := by linarith only [hr,hR]
  obtain ⟨ε,he,h1,h2⟩ := choose_penalty hm (zero_lt_one.trans_le ha)
    (mul_nonneg (stretch_nn _) d.hC)
  exact ⟨⟨N,hN.le,R,hr,_,ha,m,hm,ε,he,by unfold m; linarith,hcost,h1,h2,half,small⟩⟩

def tuning (d : Data) := Classical.choice (tuning_exists d)

variable {d : Data}

def Tuning.slope (p : Tuning d) := p.m * (1/(8*p.A))

theorem Tuning.slope_pos (p : Tuning d) : 0 < p.slope :=
  mul_pos p.hm (one_div_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans_le p.ha)))

def Tuning.grid (p : Tuning d) (t : Query) : Mesh :=
  mesh t p.R d.K (8^p.N) d.hk (by positivity) p.half

theorem Tuning.start_time (p : Tuning d) (t : Query) : (p.grid t).rem 0 = t.v := by
  change remain t 0 = t.v
  simp [remain]

end DotIntegrals.Localized
end
