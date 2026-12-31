import Unified.Absorption
import Unified.Flow

open Set MeasureTheory Filter Topology SheTheorem Unified Unified.Absorption
noncomputable section
namespace Group15V2.Halfline

/-- The zero extension includes the endpoint, on either side. -/
def killed (H : Set ℝ) (d t x y : ℝ) : ℝ := by
  classical
  exact if x ∈ H ∧ y ∈ H then heatKernel t (x-y) - heatKernel t (2*d-x-y) else 0

theorem killed_bounds {H : Set ℝ} {d t : ℝ} (side : H = Ioi d ∨ H = Iio d)
    (ht : 0 < t) (x y : ℝ) :
    killed H d t x y ∈ Icc 0 (heatKernel t (x-y)) := by
  classical
  unfold killed
  split
  next h =>
    have hxy : 0 ≤ (x-d)*(y-d) := by
      rcases side with rfl|rfl
      · exact mul_nonneg (sub_nonneg.mpr (le_of_lt h.1)) (sub_nonneg.mpr (le_of_lt h.2))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_lt h.1))
          (sub_nonpos.mpr (le_of_lt h.2))
    refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (heatKernel_nonneg _ _)⟩
    simp only [heatKernel, ite_eq_left ht]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith [hxy]) (by positivity))) (by positivity)
  next => exact ⟨le_rfl, heatKernel_nonneg _ _⟩

/-- Bound the killed initial term without smoothing the start. -/
theorem initialOrder {H : Set ℝ} {d t : ℝ} (side : H = Ioi d ∨ H = Iio d)
    (ht : 0 < t) {β σ : FiniteMeasure ℝ} (h : β.toMeasure ≤ σ.toMeasure)
    (x : ℝ) :
    (∫ y, killed H d t x y ∂β) ∈ Icc 0 (HeatStart.evolve σ t x) := by
  have mh : MeasurableSet H := by
    rcases side with rfl|rfl
    · exact measurableSet_Ioi
    · exact measurableSet_Iio
  have meas : Measurable (killed H d t x) := by
    unfold killed
    have m : MeasurableSet {y | x ∈ H ∧ y ∈ H} := (measurable_const (a:=x) mh).inter mh
    exact Measurable.ite m
      (((continuous_heatKernel ht).comp (continuous_const.sub continuous_id)).measurable.sub
        ((continuous_heatKernel ht).comp (continuous_const.sub continuous_id)).measurable)
      measurable_const
  have hi := HeatStart.slice_integrable σ ht x
  have hj := hi.mono_measure h
  have hb := killed_bounds side ht x
  have hk : Integrable (killed H d t x) β.toMeasure := by
    apply hj.mono' meas.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (hb y).1]
    exact (hb y).2
  exact ⟨integral_nonneg (fun y => (hb y).1), (integral_mono hk hj (fun y => (hb y).2)).trans
    (integral_mono_measure h (ae_of_all _ (fun y => heatKernel_nonneg _ _)) hi)⟩

abbrev Plane := ℝ × ℝ
abbrev Profile := Plane → ℝ

/-- K(p) is the damped space-time kernel, a(p) the damped initial term.
For the power scheme use n = k and xi = 1/k, with k >= 2. -/
def iter (K : Plane → Measure Plane) (a : Profile) (n ξ γ c C : ℝ) : ℕ → Profile
  | 0 => fun _ => 0
  | j+1 => fun p => step (K p) univ n ξ γ c C (a p) (iter K a n ξ γ c C j)

def value (K : Plane → Measure Plane) (a : Profile) (n ξ γ c C : ℝ) (p : Plane) :=
  ⨆ j, iter K a n ξ γ c C j p

/-- No convergence, positivity or order of the unknown iterates is assumed.
F is any full-line supersolution. It may depend on the dominating start. -/
theorem picard {n ξ γ c C : ℝ} (hn : 0 ≤ n) (hx : 0 < ξ)
    (hg : γ ∈ Icc (0 : ℝ) 1) (hc : 0 ≤ c) (hC : c * (γ * ξ ^ (γ-1)) ≤ C)
    {K L : Plane → Measure Plane} (hK : ∀ p, K p ≤ L p)
    {a b F : Profile} (ha : ∀ p, a p ∈ Icc 0 (b p)) (hF : ∀ p, 0 ≤ F p)
    (super : ∀ p, step (L p) univ n ξ γ c C (b p) F ≤ F p)
    (intF : ∀ p, Integrable (fun q => gain univ n ξ γ c C q.2 (F q)) (L p))
    (borel : ∀ j, Measurable (iter K a n ξ γ c C j)) :
    let u := value K a n ξ γ c C
    Measurable u ∧ ∀ p, u p ∈ Icc 0 (F p) ∧
      Tendsto (fun j => iter K a n ξ γ c C j p) atTop (𝓝 (u p)) ∧
      u p = step (K p) univ n ξ γ c C (a p) u := by
  let U := iter K a n ξ γ c C
  let G : Profile → Profile := fun f q => gain univ n ξ γ c C q.2 (f q)
  let u := value K a n ξ γ c C
  have gm {f g : Profile} (q : Plane) (h : f q ≤ g q) : G f q ≤ G g q :=
    sub_nonneg.mp (gain_increment univ q.2 hn hx hg.1 hg.2 hc hC h).1
  have gp {f : Profile} (q : Plane) (h : 0 ≤ f q) : 0 ≤ G f q :=
    gain_nonneg univ q.2 hn hx hg.1 hg.2 hc hC h
  have meas (j : ℕ) : Measurable (G (U j)) :=
    (measurable_const.mul (borel j)).sub (measurable_const.mul
      ((measurable_cutoff MeasurableSet.univ n ξ γ).comp (measurable_snd.prodMk (borel j))))
  have base (p) : Integrable (G F) (K p) := (intF p).mono_measure (hK p)
  have dom (j : ℕ) (q : Plane) (h : U j q ∈ Icc 0 (F q)) : ‖G (U j) q‖ ≤ G F q := by
    rw [Real.norm_of_nonneg (gp (f:=U j) q h.1)]
    exact gm (f:=U j) (g:=F) q h.2
  have bd (j : ℕ) : ∀ p, U j p ∈ Icc 0 (F p) := by
    induction j with
    | zero => exact fun p => ⟨le_rfl,hF p⟩
    | succ j ih =>
      intro p
      have hmem := (base p).mono' (meas j).aestronglyMeasurable
        (ae_of_all _ (fun q => dom j q (ih q)))
      change a p + (∫ q, G (U j) q ∂K p) ∈ Icc 0 (F p)
      refine ⟨add_nonneg (ha p).1 (integral_nonneg fun q => gp (f:=U j) q (ih q).1),?_⟩
      refine le_trans (add_le_add (ha p).2 ?_) (super p)
      exact (integral_mono hmem (base p) (fun q => gm (f:=U j) (g:=F) q (ih q).2)).trans
        (integral_mono_measure (hK p) (ae_of_all _ (fun q => gp (f:=F) q (hF q))) (intF p))
  have mem (p j) : Integrable (G (U j)) (K p) :=
    (base p).mono' (meas j).aestronglyMeasurable (ae_of_all _ (fun q => dom j q (bd j q)))
  have inc (j : ℕ) : ∀ p, U j p ≤ U (j+1) p := by
    induction j with
    | zero => exact fun p => (bd 1 p).1
    | succ j ih =>
      intro p
      exact step_mono (K p) univ hn hx hg.1 hg.2 hc hC (le_refl (a p))
        (ae_of_all _ ih) (mem p j) (mem p (j+1))
  have bounded (p) : BddAbove (range (fun j => U j p)) :=
    ⟨F p,by rintro _ ⟨j,rfl⟩; exact (bd j p).2⟩
  have lim (p) : Tendsto (fun j => U j p) atTop (𝓝 (u p)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun j => inc j p)) (bounded p)
  refine ⟨measurable_of_tendsto_metrizable borel (tendsto_pi_nhds.mpr lim),?_⟩
  intro p
  refine ⟨⟨ge_of_tendsto' (lim p) (fun j => (bd j p).1),
    le_of_tendsto' (lim p) (fun j => (bd j p).2)⟩,lim p,?_⟩
  have gl (q : Plane) : Tendsto (fun j => G (U j) q) atTop (𝓝 (G u q)) := by
    have gap (j) : G u q - G (U j) q ∈ Icc 0 (C * (u q - U j q)) :=
      gain_increment univ q.2 hn hx hg.1 hg.2 hc hC (le_ciSup (f:=fun j => U j q) (bounded q) j)
    have hl : Tendsto (fun j => G u q - C * (u q - U j q)) atTop (𝓝 (G u q)) := by
      simpa using (tendsto_const_nhds (x:=G u q) (f:=atTop (α:=ℕ))).sub
        (((lim q).const_sub (u q)).const_mul C)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun j => by linarith [(gap j).2]) (fun j => sub_nonneg.mp (gap j).1)
  have hi := tendsto_integral_of_dominated_convergence (μ:=K p)
    (F:=fun j => G (U j)) (f:=G u) (G F)
    (fun j => (meas j).aestronglyMeasurable) (base p)
    (fun j => ae_of_all _ fun q => dom j q (bd j q)) (ae_of_all _ gl)
  have hs : Tendsto (fun j => a p + ∫ q, G (U j) q ∂K p) atTop (𝓝 (u p)) :=
    (lim p).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hs (hi.const_add (a p))

/-- A separate consequence of removing damping. -/
theorem mass {β : FiniteMeasure ℝ} {t : ℝ} (ht : 0 < t)
    {v : ℝ → ℝ} (hm : Measurable v) (hp : ∀ x, 0 ≤ v x)
    (hb : ∀ x, v x ≤ HeatStart.evolve β t x) :
    Integrable v ∧ (∫ x, v x) ≤ β.toMeasure.real univ := by
  have hf := HeatStart.integrable β ht
  have hi : Integrable v := hf.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (hp x)]
    exact hb x)
  exact ⟨hi, (integral_mono hi hf hb).trans_eq (HeatStart.mass β ht)⟩

end Group15V2.Halfline
