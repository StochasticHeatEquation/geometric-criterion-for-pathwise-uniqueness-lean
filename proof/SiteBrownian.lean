import CellMoment

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

variable {μ : Measure ℝ} {X J : ℝ≥0 → Ω → sites n → ℝ}

def coefficient (ξ γ : ℝ) (X : ℝ≥0 → Ω → sites n → ℝ) (i : sites n) (s : ℝ≥0) (ω : Ω) :=
  Real.sqrt 2 / (1/(n:ℝ)) * sigma0 ξ γ (X s ω i)

theorem coefficient_moment (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {t : ℝ≥0} {i : sites n} (h : MomentPath P t (fun s ω => X s ω i)) :
    MomentPath P t (coefficient ξ γ X i) :=
  (h.lip (sigma0_lipschitz hξ hg hg') (sigma0_zero _ _)).mul continuous_const

omit [IsProbabilityMeasure P] in
theorem coefficient_ad (ξ γ : ℝ) {i : sites n} (h : Adapted F (fun s ω => X s ω i)) :
    Adapted F (coefficient ξ γ X i) := by
  intro s
  let : MeasurableSpace Ω := F s
  exact measurable_const.mul ((show Measurable (sigma0 ξ γ) by unfold sigma0; fun_prop).comp (h s))

theorem pay_step (W : WhiteNoise P F) (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ)
    (hg' : γ ≤ 1) (X : ℝ≥0 → Ω → sites n → ℝ) (i : sites n) {a b : ℝ≥0} (hab : a ≤ b) :
    let M := whiteModel hn hξ hg hg'
    stepPay W (spatial M i) (coefficient ξ γ X i) a b =ᵐ[P]
      fun ω => cellNoise M.l M.e M.b X i a ω * (brownian W M i b ω - brownian W M i a ω) := by
  intro M
  filter_upwards [noise_diff W M i hab] with ω hw
  simp only [stepPay,coefficient,cellNoise,hw]
  have hh := M.hl
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
  change Real.sqrt 2 / M.l * M.b (X a ω i) * _ =
    Real.sqrt 2 / Real.sqrt M.l * 1 * M.b (X a ω i) * (_ / Real.sqrt M.l)
  have hs := Real.sq_sqrt hh.le
  field_simp
  rw [hs]
  ring

theorem pay_ito (W : WhiteNoise P F) (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ)
    (hg' : γ ≤ 1) (X : ℝ≥0 → Ω → sites n → ℝ) (i : sites n) (k : ℕ) (t : ℝ≥0) :
    let M := whiteModel hn hξ hg hg'
    meshPay W (spatial M i) (coefficient ξ γ X i) k t =ᵐ[P]
      itoApprox (cellNoise M.l M.e M.b X i) (brownian W M i) k t := by
  intro M
  have ha (j : ℕ) := pay_step W hn hξ hg hg' X i (mesh_mono k (Nat.le_succ j))
  filter_upwards [ae_all_iff.mpr ha,pay_step W hn hξ hg hg' X i (mesh_bracket k t).1]
    with ω h h'
  simp only [meshPay,itoApprox,leftSum,meshValues,meshChange,Pi.sub_apply]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => h j) h'

variable [F.IsRightContinuous] [F.IsComplete P] [IsFiniteMeasure μ]

theorem site_band (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {t : ℝ≥0} (h : SiteEquation W μ t ξ γ X J) (i : sites n) :
    Reads W (fun ω => J t ω i)
      (band (spatial (whiteModel hn hξ hg hg') i) t (coefficient ξ γ X i)) := by
  have r := (given_reads hn t.coe_nonneg hξ hg hg' h).2.1 i t
  simp only [min_self,Real.toNNReal_coe] at r
  refine reads_congr r EventuallyEq.rfl (ae_of_all _ fun z => ?_)
  have e : (spatial (whiteModel hn hξ hg hg') i).carrier = tile n i.val :=
    zone_tile hn _ _ hξ hg hg' i
  by_cases ht : z.1 ∈ Ico (0:ℝ) t <;> by_cases hx : z.2.2 ∈ tile n i.val <;>
    simp [band,before,blockNoise,coefficient,e,ht,hx,div_eq_mul_inv,mul_assoc,mul_comm]

theorem gaussian_site_solution (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : ∀ T : ℝ, 0 ≤ T → SiteEquation W μ T ξ γ X J) :
    let M := whiteModel hn hξ hg hg'
    GaussianGridSolution P F (brownian W M) M.l M.e M.b 0 X := by
  intro M
  refine ⟨(h 0 le_rfl).adapted,ae_of_all _ (h 0 le_rfl).cont,?_⟩
  intro i t
  have ht := h t t.coe_nonneg
  obtain ⟨_,_,R,r,_⟩ := given_reads hn t.coe_nonneg hξ hg hg' ht
  have hm := coefficient_moment hξ hg hg' (site_moment r (t := t) le_rfl i)
  have hc := mesh_converges hm (coefficient_ad ξ γ (ht.adapted i)) (site_band hn hξ hg hg' ht i)
  refine hc.congr (fun k => pay_ito W hn hξ hg hg' X i k t) ?_
  filter_upwards [(site_as_grid t.coe_nonneg hg ht).integral] with ω hw
  have eq := hw t (by simp) i
  change J t ω i = cellResidual (1/n) 1 (sigma0 ξ γ) 0 X t ω i
  unfold cellResidual
  linear_combination -eq

theorem gaussian_cell_equation (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : ∀ T : ℝ, 0 ≤ T → SiteEquation W μ T ξ γ X J)
    (ha : ∀ i t, Measurable[aug P (W.rawFiltration t)] (fun ω => X t ω i)) :
    cellEquation (.white W) (whiteModel hn hξ hg hg') (seed n μ) X := by
  refine ⟨?_,ha,gaussian_site_solution hn hξ hg hg' h⟩
  filter_upwards [site_initial le_rfl hg (h 0 le_rfl)] with ω hw
  exact funext fun i => (hw i).2

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.pay_ito
#print axioms Unified.Theory12.DC30.pay_ito
#check Unified.Theory12.DC30.site_band
#print axioms Unified.Theory12.DC30.site_band
#check Unified.Theory12.DC30.gaussian_site_solution
#print axioms Unified.Theory12.DC30.gaussian_site_solution
#check Unified.Theory12.DC30.gaussian_cell_equation
#print axioms Unified.Theory12.DC30.gaussian_cell_equation
