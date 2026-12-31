import Group12Main.Descent
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12.Drift
universe v
variable {K : Law} {α γ k b s D l m C : ℝ}

/-- For fixed s chosen below, both the ordinary and the enlarged moment
    have a pullback price against the same input Y_D. -/
theorem bounded_region (actual : actualLaw.{v} K α γ) (hd : 128 ≤ D)
    (hs : s ∈ Ioo (0:ℝ) 1)
    (h₁ : 1+(D-1)*s ∈ Icc (1:ℝ) 64) (h₂ : 1+(2*D-1)*s ∈ Icc (1:ℝ) D)
    {R : ℝ} (hr : 1 ≤ R) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ ∉ region M, moment μ 1 ≤ R →
      ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 12,
      act (full K (powerIndex α γ) s) (W D l m) μ ≤ s^(3/2:ℝ) * W D l m μ := by
  let k := powerIndex α γ
  let S := s^(-k)
  let T := Real.sqrt D
  let B := S*T
  have hp := hs.1
  have dp : 0 < D := by linarith
  have sp : 0 < S := Real.rpow_pos_of_pos hp _
  have tp : 0 < T := Real.sqrt_pos.mpr dp
  have bp : 0 ≤ B := (mul_pos sp tp).le
  have uc : s ∈ Ioc (0:ℝ) 1 := ⟨hp,hs.2.le⟩
  obtain ⟨a,pa,ua,pay⟩ := choose_a (Real.rpow_pos_of_pos hp (3/2:ℝ)) bp hr
  obtain ⟨L,_,ext⟩ := exterior dp (by positivity : 0 < a^9)
  obtain ⟨J,pj,occ⟩ := compact_output actual hs L
  let τ := a^4/(J+1)
  let δ := a^9/(2*S*T)
  have pt : 0 < τ := by unfold τ; positivity
  have pd : 0 < δ := by unfold δ; positivity
  obtain ⟨c,pc,mix⟩ := moment_margin pd
    (show 1+(D-1)*s ∈ Ioc (0:ℝ) 64 from ⟨zero_lt_one.trans_le h₁.1,h₁.2⟩)
  obtain ⟨M,pm,out⟩ := ratio_box pt (zero_lt_one.trans_le hr) (div_pos pd pc)
  refine ⟨M,pm,?_⟩
  intro μ outside hz l hl m hm
  by_cases z : μ = 0
  · subst μ
    rw [(zeroW actual hl s D m dp).1,(zeroW actual hl s D m dp).2,mul_zero]
  let x : State := ⟨μ,z⟩
  let Q := full K k s μ
  letI : IsProbabilityMeasure Q := probQ actual uc μ
  have iy := (actual_mean actual uc dp μ).1
  have iu := (actual_mean actual uc (show 0 < 2*D by positivity) μ).1
  have yu : (∫ ν, moment ν (2*D) ∂Q) ≤ B * moment μ D := by
    rw [(actual_mean actual uc (show 0 < 2*D by positivity) μ).2]
    exact (mul_le_mul_of_nonneg_left (heat_dom h₂ μ) sp.le).trans_eq (mul_assoc _ _ _).symm
  have small : (∫ ν, moment ν D ∂Q) ≤ a^9 * moment μ D ∨
      (Q.real (occupied L) ≤ a^4 ∧ ∀ ν ∉ occupied L, moment ν D ≤ a^9 * moment ν (2*D)) := by
    rcases le_total (Y x) τ with ht|ht
    · right
      refine ⟨(occ μ).trans ?_,ext⟩
      have t : (J+1)*Y x ≤ a^4 := (le_div_iff₀' (by positivity : 0 < J+1)).mp ht
      exact (mul_le_mul_of_nonneg_right (by linarith : J ≤ J+1) (yp x).le).trans t
    left
    have skip : x ∉ box Y Z M := fun h => outside ⟨h.2,h.1⟩
    rw [(actual_mean actual uc dp μ).2]
    exact budget pa sp tp pc
      (heat_dom (show (128:ℝ) ∈ Icc (1:ℝ) D from ⟨by norm_num,hd⟩) μ)
      (out x skip ht hz) (mix x)
  have priced := mean_low (A := occupied L) (Y := fun ν => moment ν D)
    (U := fun ν => moment ν (2*D)) (Z := fun ν => moment ν 1)
    iy iu (fun ν => tail_nonneg ν D) (fun ν => tail_nonneg ν (2*D))
    (fun ν => tail_nonneg ν 1) (moment_pos x dp) (tail_nonneg μ 1) hz pa ua hl hm
    (intW actual dp hl (by linarith [hm.1]) uc μ) bp (cost_mean (D := D) actual uc (by linarith) μ)
    yu (occ_meas L) small
  exact priced.trans (mul_le_mul_of_nonneg_right pay
    (weight_nn (tail_nonneg μ D) (tail_nonneg μ 1) l m))

/-- The cost on a box is additive even if its Y_D coordinate is unbounded. -/
theorem box_cost (actual : actualLaw.{v} K α γ) (hd : 128 ≤ D)
    (hs : s ∈ Ioo (0:ℝ) 1) (h₁ : 1+(D-1)*s ∈ Icc (1:ℝ) 64)
    {M : ℝ} {μ : FM} (inbox : μ ∈ region M)
    (hl : l ∈ Icc (1/8:ℝ) (3/4)) (hm : m ∈ Icc (6:ℝ) 12) :
    act (full K (powerIndex α γ) s) (W D l m) μ ≤
      1 + s^(-powerIndex α γ) * (Real.sqrt 128 * M) := by
  have uc : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  letI := probQ actual uc μ
  have dp : 0 < D := by linarith
  obtain ⟨iy,e⟩ := actual_mean actual uc dp μ
  have hn : 0 ≤ m := by linarith [hm.1]
  apply mean_base (Y := fun ν => moment ν D) (Z := fun ν => moment ν 1)
    iy (fun ν => tail_nonneg ν D) (fun ν => tail_nonneg ν 1) hl hn (intW actual dp hl hn uc μ)
  rw [e]
  exact mul_le_mul_of_nonneg_left
    ((wide_time (show 1+(D-1)*s ∈ Icc (1:ℝ) 128 from ⟨h₁.1,by linarith [h₁.2]⟩) μ).trans
      (mul_le_mul_of_nonneg_left inbox.2 (Real.sqrt_nonneg _))) (Real.rpow_nonneg hs.1.le _)

/-- Quantifiers are over the full real rectangle. There is no assumed
    spectral estimate, ordered difference, smoothing or auxiliary drift. -/
theorem actual_family (actual : actualLaw.{v} K α γ) (hd : 128 ≤ D) :
    let k := powerIndex α γ
    ∃ s C M : ℝ, s ∈ Ioo (0:ℝ) 1 ∧ 0 ≤ C ∧ 0 < M ∧
      ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 12,
      (∀ t ∈ Ioc (0:ℝ) 1, ∀ μ, Integrable (W D l m) (full K k t μ)) ∧
      (∀ t ∈ Icc s 1, ∀ μ, act (full K k t) (W D l m) μ ≤ C * W D l m μ) ∧
      ∀ μ, act (full K k s) (W D l m) μ ≤
        s^(3/2:ℝ) * W D l m μ + (region M).indicator (fun _ => C) μ := by
  let k := powerIndex α γ
  obtain ⟨s,hs,us,tiny,h₁,h₂⟩ := choose_scale hd
  obtain ⟨B,_,tail⟩ := drop64 actual
  have d1 : 1 ≤ D := by linarith
  have uc : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  obtain ⟨R,hr,cut⟩ := choose_R (speed hs.1 us (power_half actual) d1 tiny) B
  obtain ⟨M,pm,low⟩ := bounded_region actual hd hs h₁ h₂ hr
  obtain ⟨T,pt,short⟩ := short_all actual d1 hs
  let L := 1 + s^(-k) * (Real.sqrt 128 * M)
  refine ⟨s,max T L,M,hs,pt.trans (le_max_left _ _),pm,?_⟩
  intro l hl m hm
  have wp (μ : FM) : 0 ≤ W D l m μ :=
    weight_nn (tail_nonneg μ D) (tail_nonneg μ 1) _ _
  refine ⟨fun t ht μ => intW actual (by linarith) hl (by linarith [hm.1]) ht μ,
    fun t ht μ => (short l hl m hm t ht μ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (wp μ)),?_⟩
  intro μ
  by_cases hin : μ ∈ region M
  · rw [indicator_of_mem hin]
    exact (box_cost actual hd hs h₁ hin hl hm).trans ((le_max_right T L).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hs.1.le _) (wp μ))))
  rw [indicator_of_notMem hin,add_zero]
  rcases le_or_gt (moment μ 1) R with h|h
  · exact low μ hin h l hl m hm
  have hz := hr.trans h.le
  exact (large_read actual d1 uc μ hz hl hm (tail s uc μ hz)).trans
    (mul_le_mul_of_nonneg_right (cut _ h) (wp μ))

end SHEUnified.Group12.Drift
end

#check SHEUnified.Group12.Drift.bounded_region
#print axioms SHEUnified.Group12.Drift.bounded_region
#check SHEUnified.Group12.Drift.box_cost
#print axioms SHEUnified.Group12.Drift.box_cost
#check SHEUnified.Group12.Drift.actual_family
#print axioms SHEUnified.Group12.Drift.actual_family
