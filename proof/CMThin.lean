import CMShotPair

/-! Choose one thin band before choosing any scale or initial
condition. Its width may be required to be arbitrarily small. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical Unified.Theory09
variable {a : Index} {c : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) {h s t : ℝ≥0} {B : Window a}
    {f : Ω × Point → ℝ}

open Unified.Local17.Zoom.Jump (markUnit)
variable {q R : ℝ} {x : ℝ}

open Topology

def rate (a : Index) (c : ℝ) := massUnit a c / 8

theorem rate_pos (a : Index) (hc : 1 < c) : 0 < rate a c :=
  div_pos (mass_pos a hc) (by norm_num)

theorem rate_continuous (a : Index) : ContinuousAt (rate a) 1 := by
  unfold rate massUnit width
  exact (continuousAt_const.mul (continuousAt_const.sub
    (continuousAt_id.rpow_const (Or.inl (by norm_num))))).div_const _

theorem thin (a : Index) {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 ≤ M) (hq : 1 < q) :
    ∃ c R : ℝ, 1 < c ∧ c < 1+ε ∧ 0 < R ∧
      R * (rate a c)^2 + R^(1-q)*(rate a c*M/2) ≤ (rate a c*m/2)/2 := by
  let d := 4*(M+1)/m
  have hd : 0 < d := by unfold d; positivity
  let R := d ^ (q-1)⁻¹
  have hr : 0 < R := Real.rpow_pos_of_pos hd _
  have he : R^(1-q) = d⁻¹ := by
    rw [show 1-q = -(q-1) by ring,Real.rpow_neg hr.le]
    exact congrArg Inv.inv (Real.rpow_inv_rpow hd.le (by linarith))
  have h1 : R^(1-q)*M ≤ m/4 := by
    rw [he,inv_mul_le_iff₀ hd]
    unfold d
    field_simp
    linarith
  have h0 : rate a 1 < m/8/R := by
    rw [rate,massUnit,width_one,mul_zero,zero_div]; positivity
  have h2 : ∀ᶠ c in 𝓝[>] (1:ℝ), rate a c < m/8/R :=
    ((rate_continuous a).eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ c in 𝓝[>] (1:ℝ), c < 1+ε :=
    (eventually_lt_nhds (lt_add_of_pos_right (1:ℝ) hε)).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,hc,hc',hl⟩ := (eventually_mem_nhdsWithin.and (h3.and h2)).exists
  have h4 := rate_pos a hc
  refine ⟨c,R,hc,hc',hr,?_⟩
  have he1 := mul_le_mul_of_nonneg_left h1 h4.le
  have he2 := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hr).mp hl).le h4.le
  linarith only [he1,he2]

end DotCM.Gate
#check @DotCM.Gate.rate_pos
#print axioms DotCM.Gate.rate_pos
#check @DotCM.Gate.rate_continuous
#print axioms DotCM.Gate.rate_continuous
#check @DotCM.Gate.thin
#print axioms DotCM.Gate.thin
