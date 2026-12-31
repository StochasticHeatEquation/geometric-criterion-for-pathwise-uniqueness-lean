import Unified.ResolveCover
import Unified.ResolveDynamics

/-! Perturbation at the initial law. On a small interval of heat widths
use the bound by one. At the remaining widths a countable cover controls
every possible maximizing test, allowing a single kernel for all starts. -/
open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve

variable {I J : Law} [IsProbabilityMeasure I] [IsProbabilityMeasure J] {δ ε L l η E C : ℝ}

private theorem initial_error (hδ : 0 < δ) (hε : 0 < ε) {U : Set State}
    (hu : ∀ μ ∈ U, ∀ ν ∈ U, ∀ f : Probe, f.mass ≤ L → ∀ w ≥ δ,
      (f.smooth w).test μ - (f.smooth w).test ν ≤ ε)
    (hI : ∀ᵐ μ ∂I, μ ∈ U) (hJ : ∀ᵐ ν ∂J, ν ∈ U)
    (f : Probe) (hf : f.mass ≤ L) (w : ℝ) (hw : 0 < w) :
    2*w*((f.smooth w).result I - (f.smooth w).result J) ≤ 2*w*ε + 2*δ := by
  let g := f.smooth w
  rcases le_total w δ with hd | hd
  · have ht := (g.result_bounds I).2
    rw [probReal_univ] at ht
    have he := (sub_le_self _ (g.result_bounds J).1).trans ht
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*w)).trans ?_
    linarith [mul_nonneg hw.le hε.le]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2*w)).trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2*δ))
  rw [sub_le_iff_le_add]
  have hk (μ) (hm : μ ∈ U) : g.test μ ≤ ε + g.result J := by
    have hh := integral_mono_ae (integrable_const (μ:=J) (g.test μ))
      ((integrable_const ε).add (g.integrable J))
      (hJ.mono fun ν hn => sub_le_iff_le_add.mp (hu μ hm ν hn f hf w hd))
    simpa only [Pi.add_apply,integral_add (integrable_const ε) (g.integrable J),
      integral_const,probReal_univ,one_smul] using! hh
  simpa only [integral_const,probReal_univ,one_smul] using! integral_mono_ae (g.integrable I)
    (integrable_const _) (hI.mono hk)

theorem stability (p : Parameters) (hl : 1 ≤ l) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hη : 0 < η) (hε : 0 < ε) :
    ∃ U : ℕ → Set State, (∀ n, MeasurableSet (U n)) ∧ (∀ μ, ∃ n, μ ∈ U n) ∧
    ∀ n {P Q I J V W : Law} [IsFiniteMeasure P] [IsFiniteMeasure Q]
      [IsProbabilityMeasure I] [IsProbabilityMeasure J]
      [IsProbabilityMeasure V] [IsProbabilityMeasure W],
      P.real univ ≤ 1 → Generator P I V p.a p.j l E → Generator Q J W p.a p.j l E →
      Envelope P p.q C → Envelope Q p.q C →
      (∀ᵐ μ ∂I, μ ∈ U n) → (∀ᵐ μ ∂J, μ ∈ U n) →
      ∀ f, level P Q η f ≤ (E+2*ε)/l := by
  let L := 1/η
  have hL : 0 < L := by unfold L; positivity
  have hl' := zero_lt_one.trans_le hl
  obtain ⟨A,hA,hr⟩ := uniform_rate_params hC hη p.ha p.ha' p.hj p.hjq
    (p.hqa.trans_le p.ha').le hL.le
  let M := A+2*l
  have hm : 0 ≤ M := by unfold M; positivity
  let δ := exp (-M)*ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨U,hu,hc,hclose⟩ := Cover.small_cover hδ hL hε
  refine ⟨U,hu,hc,?_⟩
  intro n P Q I J V W _ _ _ _ _ _ h1 hP hQ hP' hQ' hI hJ f
  let S := sSup (range (level P Q η))
  have hb : BddAbove (range (level P Q η)) := by
    refine ⟨P.real univ,?_⟩
    rintro _ ⟨g,rfl⟩
    exact (level_bound hη.le g).trans (sub_le_self _ (mul_nonneg hη.le g.mass_nonneg))
  have hs (g) : level P Q η g ≤ S := le_csSup hb (mem_range_self g)
  refine (hs f).trans ?_
  rw [le_div_iff₀ hl',mul_comm]
  by_contra! h
  let κ := l*S-E-ε
  have hk : ε < κ := by unfold κ; linarith
  have hp : 0 < S := pos_of_mul_pos_right (lt_trans (by positivity) h) hl'.le
  have hmax : S ≤ max 0 (S-(exp (-M)*κ - 2*δ)) := by
    apply csSup_le ⟨_,mem_range_self f⟩
    rintro _ ⟨g,rfl⟩
    rcases le_total (level P Q η g) 0 with h0 | h0
    · exact h0.trans (le_max_left ..)
    have hg : g.mass ≤ L := by
      rw [show L = _ from rfl,le_div_iff₀ hη,mul_comm]
      exact (sub_nonneg.mp (h0.trans (level_bound hη.le g))).trans h1
    have hgap := deficit hδ.le (G:=fun w => S-level P Q η (g.smooth w))
      (continuous_const.sub (level_cont P Q η g)) (fun x => sub_nonneg.mpr (hs _))
      hm (hε.trans hk).le (fun w hw => by
        obtain ⟨k,hk'⟩ := (g.smooth w).pow_exists p.ha
        obtain ⟨d,hd,hb⟩ := slope_bound hP hQ hη.le hl'.le hE hs g hw hk'
          (hr hP' hQ' hs g hg w hw k hk')
        refine ⟨d,hd,hb.trans ?_⟩
        unfold M κ
        linarith only [initial_error hδ hε (hclose n) hI hJ g hg w hw.1])
    simp only [level,diff,Probe.mass_smooth,Probe.result_smooth_zero] at hgap
    exact (le_sub_comm.mp hgap).trans (le_max_right ..)
  have hz : 0 < exp (-M)*κ - 2*δ := by
    unfold δ
    linarith only [mul_lt_mul_of_pos_left hk (exp_pos (-M)),mul_pos (exp_pos (-M)) hε]
  exact (max_lt hp (sub_lt_self _ hz)).not_ge hmax

end Unified.Resolve
