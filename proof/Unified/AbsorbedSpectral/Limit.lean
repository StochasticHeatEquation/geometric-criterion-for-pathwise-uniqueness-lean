import Unified.AbsorbedSpectral.Pass

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Theory06.Vague (Chart tests Code code density withinY)
open Local17 Local17.Physical
universe v
variable {Ω : ℕ → Type v} [m : ∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
variable {Q : ℕ → ProbabilityMeasure Slice} {R : ProbabilityMeasure Slice}
variable {x : ∀ n, Ω n → Slice} {Y Z : ∀ n, Ω n → FM}
variable {Φ : FM → ℝ} {γ c : ℝ} {b : ℕ → ℝ} {f : ℝ → ℝ}

def actualGap (a : chartData Φ) (γ c : ℝ) (f : ℝ → ℝ) (z : Slice) :=
  |chartValue a (density (Theory06.Vague.transform γ f (read z.1.1))) -
    c*chartValue a (density (Theory06.Vague.transform γ f (read z.1.2)))|

def identityBad (a : chartData Φ) (γ c : ℝ) (f : ℝ → ℝ) (m j : ℕ) : Set Slice :=
  {z | z ∈ levels ∧ z.2.1 ≤ (m:ℝ) ∧ z.2.2 ≤ (m:ℝ) ∧
    1/((j:ℝ)+1) < actualGap a γ c f z}

theorem limit_levels (h : ShortLimitData P Q x Y Z Φ γ f b)
    (lim : Tendsto Q atTop (𝓝 R)) : ∀ᵐ z ∂(R : Measure Slice), z ∈ levels := by
  apply closed_support levels_closed lim
  intro n
  rw [← h.law n]
  exact (ae_map_iff (h.meas n).aemeasurable levels_closed.measurableSet).mpr (h.levels n)

theorem identityBad_null (a : chartData Φ) (hg : γ ∈ Ico 0 1) (hf : control f)
    (hb : Tendsto b atTop (𝓝 c)) (h : ShortLimitData P Q x Y Z Φ γ f b)
    (lim : Tendsto Q atTop (𝓝 R)) (m j : ℕ) :
    (R : Measure Slice) (identityBad a γ c f m j) = 0 := by
  by_contra hn
  obtain ⟨τ,hτ,hτ'⟩ := exists_between (pos_iff_ne_zero.mpr hn)
  obtain ⟨D,hD⟩ := h.tight (τ/2) (ENNReal.half_pos hτ.ne')
  let L := max ((m:ℝ)+1) D
  have hL : (m:ℝ) < L := (lt_add_one _).trans_le (le_max_left _ _)
  obtain ⟨H,hH,heq⟩ := chart_extend a L
  let ε := 1/((j:ℝ)+1)
  have hε : 0 < ε := by positivity
  have ht : ∀ᶠ n in atTop, P n (weightBad Y Z L n) ≤ τ/2 :=
    hD.mono fun n hn => (measure_mono (weightBad_mono (le_max_right _ _) n)).trans hn
  have hg' := gap_bad_prob a hg hf hb h hε hH heq hτ ht
  have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim (openBad_open hH hg hf (L:=L) (ε:=ε) (c:=c))
  have hupper := liminf_le_of_frequently_le' hg'.frequently
  have hs : identityBad a γ c f m j ⊆ openBad H γ c f L ε := by
    intro z hz
    have h1 := hz.2.1.trans_lt hL
    have h2 := hz.2.2.1.trans_lt hL
    have he := chartGap_eq (c:=c) a heq hg.2 hf hz.1 h1.le h2.le
    exact ⟨h1,h2,by rw [he]; exact hz.2.2.2⟩
  exact (not_lt_of_ge ((measure_mono hs).trans (hp.trans hupper))) hτ'

/-- Open-set passage replaces the Skorokhod realization by a direct
Portmanteau argument on precisely the original joint cut law and
the actual bounded-Y spectral extensions. -/
theorem absorbed_limit (a : chartData Φ) (hg : γ ∈ Ico 0 1) (hf : control f)
    (hb : Tendsto b atTop (𝓝 c)) (h : ShortLimitData P Q x Y Z Φ γ f b)
    (lim : Tendsto Q atTop (𝓝 R)) :
    (∀ᵐ z ∂(R : Measure Slice), z ∈ levels) ∧
    ∀ᵐ z ∂(R : Measure Slice), identityAt (chartValue a) γ c f (read z.1.1) (read z.1.2) := by
  have hl := limit_levels h lim
  refine ⟨hl,?_⟩
  have hn (m j : ℕ) : ∀ᵐ z ∂(R : Measure Slice), z ∉ identityBad a γ c f m j :=
    ae_iff.mpr (by simpa only [not_not,setOf_mem_eq] using identityBad_null a hg hf hb h lim m j)
  filter_upwards [hl,ae_all_iff.mpr (fun m => ae_all_iff.mpr (hn m))] with z hz he
  obtain ⟨m,hm⟩ := exists_nat_gt (max z.2.1 z.2.2)
  have gap0 : actualGap a γ c f z = 0 := by
    by_contra hh
    have hpos : 0 < actualGap a γ c f z := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hh)
    obtain ⟨j,hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hpos)).exists
    exact he m j ⟨hz,(le_max_left _ _).trans hm.le,(le_max_right _ _).trans hm.le,hj⟩
  exact sub_eq_zero.mp (abs_eq_zero.mp gap0)

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.absorbed_limit
