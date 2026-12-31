import L38WhiteBracket
import RateIdentification

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory13.DC30

namespace WhiteSite
open Unified.Theory12 (sites SiteEquation zeroOutside siteSource site_pred site_local
  continuous_pred sigma0 seed tile tile_iff site_nonneg)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
  {n : ℕ} {ξ γ v : ℝ} {μ : Measure ℝ} {X J : ℝ≥0 → Ω → sites n → ℝ}

def readW (D : Finset ℤ) (l : ℝ) (w x : State) := l * ∑ i ∈ D, x i * w i

def driftW (D : Finset ℤ) (l : ℝ) (w x : State) := l * ∑ i ∈ D, w i * heat D l x i

def rateW (ξ γ : ℝ) (X : ℝ≥0 → Ω → sites n → ℝ) (w : State) (t : ℝ) (ω : Ω) :=
  logRate (sites n) (1/n) 2 (fun _ => 1) (exponent ξ γ 2) (cells X t ω) w

theorem heat_continuous (D : Finset ℤ) (l : ℝ) (i : ℤ) :
    Continuous (fun x : State => heat D l x i) := by
  unfold heat ext0
  split_ifs <;> fun_prop

omit m in
theorem ext_cells (X : ℝ≥0 → Ω → sites n → ℝ) (s : ℝ) (ω : Ω) (i : ℤ) :
    ext0 (sites n) (cells X s ω) i = cells X s ω i := by
  by_cases hi : i ∈ sites n <;> simp [ext0,cells,zeroOutside,hi]

omit m in
theorem heat_read (X : ℝ≥0 → Ω → sites n → ℝ) (s : ℝ) (ω : Ω)
    (i : ℤ) (hi : i ∈ sites n) :
    heat (sites n) (1/n) (cells X s ω) i =
      (zeroOutside (sites n) (X s.toNNReal ω) (i+1) +
       zeroOutside (sites n) (X s.toNNReal ω) (i-1) - 2 * X s.toNNReal ω ⟨i,hi⟩) /
          (2 * (1/(n:ℝ))^2) := by
  rw [heat,ext_cells,ext_cells,add_comm (cells X s ω (i-1))]
  simp only [cells,zeroOutside,dite_eq_left hi]

omit [F.IsComplete P] in
/-- The original site equation paired with l w, including both killed edges. -/
theorem paired_equation (hx : SiteEquation W μ v ξ γ X J) (w : State) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc (0:ℝ) v,
      readW (sites n) (1/n) w (cells X t ω) =
        readW (sites n) (1/n) w (zeroOutside (sites n) (seed n μ)) +
        (∫ s in Ioc (0:ℝ) t, driftW (sites n) (1/n) w (cells X s ω)) +
        weightedJ w J t.toNNReal ω := by
  filter_upwards [hx.equation] with ω he t ht
  have each : ∀ i ∈ sites n, cells X t ω i * w i =
      zeroOutside (sites n) (seed n μ) i * w i +
      (∫ s in Ioc (0:ℝ) t, w i * heat (sites n) (1/n) (cells X s ω) i) +
      w i * zeroOutside (sites n) (J t.toNNReal ω) i := by
    intro i hi
    have eqn := he t ht ⟨i,hi⟩
    rw [intervalIntegral.integral_of_le ht.1] at eqn
    rw [integral_const_mul]
    simp_rw [heat_read X _ ω i hi]
    simp only [cells,zeroOutside,dite_eq_left hi] at eqn ⊢
    rw [eqn]
    ring
  have integr (i : ℤ) : IntegrableOn
      (fun s => w i * heat (sites n) (1/n) (cells X s ω) i) (Ioc (0:ℝ) t) :=
    (continuous_const.mul ((heat_continuous (sites n) (1/n) i).comp
      (cells_cont hx.cont ω))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  unfold readW driftW weightedJ
  rw [Finset.sum_congr rfl each,Finset.sum_add_distrib,Finset.sum_add_distrib,
    integral_const_mul,integral_finsetSum _ (fun i _ => integr i)]
  ring

omit m in
/-- Integrate the actual rate only on the nonnegative part of the path,
where the original white identification applies. -/
theorem rate_integral (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ)
    (hc : ∀ ω j, Continuous (fun t => X t ω j)) {w : State}
    (hw : ∀ i ∈ sites n, 0 ≤ w i) {ω : Ω} {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ s ∈ Icc (0:ℝ) t, ∀ i ∈ sites n, 0 ≤ cells X s ω i) :
    IntegrableOn (fun s => rateW ξ γ X w s ω) (Ioc 0 t) ∧
    (∫ s in Ioc (0:ℝ) t, rateW ξ γ X w s ω) =
      -(∫ s in Ioc (0:ℝ) t, driftW (sites n) (1/n) w (cells X s ω)) +
        clockW ξ γ X w t.toNNReal ω / 2 := by
  let b := fun s => driftW (sites n) (1/n) w (cells X s ω)
  let q := fun s => variance (sites n) (1/n) ξ γ w (cells X s ω)
  have cs (i : ℤ) : Continuous (fun s => w i * heat (sites n) (1/n) (cells X s ω) i) :=
    ((heat_continuous (sites n) (1/n) i).comp (cells_cont hc ω)).const_mul (w i)
  have cb : Continuous b := (continuous_finsetSum (sites n) fun i _ => cs i).const_mul (1/(n:ℝ))
  have cq : Continuous q := (var_cont (sites n) (1/n) ξ hg w).comp (cells_cont hc ω)
  have ib : Integrable b (volume.restrict (Ioc 0 t)) :=
    cb.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have iq : Integrable q (volume.restrict (Ioc 0 t)) :=
    cq.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : (fun s => rateW ξ γ X w s ω) =ᵐ[volume.restrict (Ioc 0 t)]
      (fun s => -b s + (1/2:ℝ) * q s) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
      white_rate (l := 1/n) (by positivity) hξ hg (hx s ⟨hs.1.le,hs.2⟩) hw
  refine ⟨(ib.neg.add (iq.const_mul (1/2:ℝ))).congr he.symm,?_⟩
  have ibn : Integrable (fun s => -b s) (volume.restrict (Ioc 0 t)) := ib.neg
  rw [integral_congr_ae he,integral_add ibn (iq.const_mul (1/2:ℝ)),
    integral_neg,integral_const_mul,clockW,Real.toNNReal_of_nonneg ht]
  simp only [b,q,NNReal.coe_mk]
  ring

end WhiteSite
end Unified.Theory13.DC30
