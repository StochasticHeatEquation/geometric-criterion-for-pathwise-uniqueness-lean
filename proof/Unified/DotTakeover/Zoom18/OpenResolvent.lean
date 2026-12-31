import Unified.DotTakeover.Zoom18.OrdinaryImports

/-! Weak-topology continuity of the discounted Laplace trajectories.
The comparison is the one in Unified.ResolveStability and
Unified.ResolveCells, now performed on open heat balls and strict mass
caps. Private helper proofs are kept local to avoid changes to any of
the baseline modules. -/
open MeasureTheory Set Filter Real TopologicalSpace Unified Unified.Resolve
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group11.Discount
universe v

/-- A fixed positive heat lag turns weak convergence into L1 convergence. -/
theorem heat_image {r : ℝ} (hr : 0 < r) : Continuous (Cover.image hr) := by
  letI : SecondCountableTopology State := Theory15.stateSecondCountable
  apply continuous_iff_continuousAt.mpr
  intro μ
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hx (x : ℝ) : Continuous (fun ν : State => HeatStart.evolve ν r x) := by
    let f : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun y => SheTheorem.heatKernel r (x-y))
      ((SheTheorem.continuous_heatKernel hr).comp (continuous_const.sub continuous_id))
      (SheTheorem.heatKernel r 0) (fun y => by
        rw [Real.norm_of_nonneg (SheTheorem.heatKernel_nonneg _ _)]
        exact SheTheorem.heatKernel_le_at_zero hr _)
    exact FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id f
  let g := fun ν x => min (HeatStart.evolve ν r x) (HeatStart.evolve μ r x)
  have mg (ν) : AEStronglyMeasurable (g ν) volume :=
    ((Mild.evolve_bounded ν hr).1.min (Mild.evolve_bounded μ hr).1).aestronglyMeasurable
  have bg (ν x) : ‖g ν x‖ ≤ HeatStart.evolve μ r x := by
    rw [Real.norm_of_nonneg (le_min (HeatStart.nonneg ν r x) (HeatStart.nonneg μ r x))]
    exact min_le_right _ _
  have hg (ν) : Integrable (g ν) := (HeatStart.integrable μ hr).mono' (mg ν) (ae_of_all _ (bg ν))
  have hg' : Tendsto (fun ν => ∫ x, g ν x) (𝓝 μ) (𝓝 (∫ x, HeatStart.evolve μ r x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (HeatStart.evolve μ r)
      (Eventually.of_forall mg) (Eventually.of_forall fun ν => ae_of_all _ (bg ν))
      (HeatStart.integrable μ hr)
    refine ae_of_all _ fun x => ?_
    simpa only [g,min_self] using ((hx x).tendsto μ).min
      (tendsto_const_nhds (x:=HeatStart.evolve μ r x))
  have ht : Tendsto (fun ν : State => ∫ x, HeatStart.evolve ν r x) (𝓝 μ)
      (𝓝 (∫ x, HeatStart.evolve μ r x)) := by
    simp_rw [HeatStart.mass _ hr,← Theory15.weakRead_mass]
    exact ((continuous_apply 0).comp Theory15.weakRead_cont).tendsto μ
  have eq (ν : State) : dist (Cover.image hr ν) (Cover.image hr μ) =
      ((∫ x, HeatStart.evolve ν r x) + (∫ x, HeatStart.evolve μ r x)) -
      2 * (∫ x, g ν x) := by
    rw [Cover.distance,← integral_add (HeatStart.integrable ν hr) (HeatStart.integrable μ hr),
      ← integral_const_mul,← integral_sub ((HeatStart.integrable ν hr).fun_add
        (HeatStart.integrable μ hr)) ((hg ν).const_mul 2)]
    apply integral_congr_ae
    filter_upwards with x
    unfold g
    rcases le_total (HeatStart.evolve ν r x) (HeatStart.evolve μ r x) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring
  simp_rw [eq]
  simpa only [← two_mul, sub_self] using
    (ht.add_const (∫ x, HeatStart.evolve μ r x)).sub (hg'.const_mul 2)

variable {δ ε L l η E C : ℝ}

theorem open_cover (hδ : 0 < δ) (hL : 0 < L) (hε : 0 < ε) :
    ∃ S : ℕ → Set State, (∀ n, IsOpen (S n)) ∧ (∀ μ, ∃ n, μ ∈ S n) ∧
    ∀ n, ∀ μ ∈ S n, ∀ ν ∈ S n, ∀ f : Probe, f.mass ≤ L → ∀ w ≥ δ,
      (f.smooth w).test μ - (f.smooth w).test ν ≤ ε := by
  let : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  let y := denseSeq Cover.Space
  have hr : 0 < (δ/2)^2 := by positivity
  let c := ε/(2/δ*L)/2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨fun n => {μ | dist (Cover.image hr μ) (y n) < c},
    fun _ => isOpen_lt ((heat_image hr).dist continuous_const) continuous_const,
    fun μ => Metric.denseRange_iff.mp (denseRange_denseSeq _) (Cover.image hr μ) c hc,?_⟩
  intro n μ hm ν hn f hf w hw
  refine (Cover.close hδ hL.le μ ν f hf hw).trans ?_
  rw [← le_div_iff₀ (by positivity)]
  refine (dist_triangle_right _ _ (y n)).trans ?_
  have he : c+c = ε/(2/δ*L) := by unfold c; ring
  exact (add_le_add (le_of_lt hm) (le_of_lt hn)).trans_eq he

variable {I J : Law} [IsProbabilityMeasure I] [IsProbabilityMeasure J]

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

theorem open_stability (p : Parameters) (hl : 1 ≤ l) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hη : 0 < η) (hε : 0 < ε) :
    ∃ U : ℕ → Set State, (∀ n, IsOpen (U n)) ∧ (∀ μ, ∃ n, μ ∈ U n) ∧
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
  obtain ⟨U,hu,hc,hclose⟩ := open_cover hδ hL hε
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


open Unified.Shift
local instance : BorelSpace State := Theory15.stateBorel

private theorem horizon (hl : 1 ≤ l) (hε : 0 < ε) :
    ∃ T : ℝ≥0, 0 < T ∧ exp (-l*T) ≤ ε := by
  let T := (ε⁻¹).toNNReal
  have ht : (T:ℝ) = ε⁻¹ := coe_toNNReal _ (by positivity)
  refine ⟨T,toNNReal_pos.mpr (by positivity),?_⟩
  rw [neg_mul,exp_neg,ht]
  refine inv_le_of_inv_le₀ hε ?_
  exact (le_mul_of_one_le_left (by positivity : 0 ≤ ε⁻¹) hl).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

private theorem cell_error (f : Probe) (hl : 1 ≤ l) (hε : 0 < ε)
    {η E P Q x y} (hη : η = ε/(8*(f.mass+1))) (hE : 0 ≤ E)
    (he : E ≤ ε/8) (hx : x - f.result P ≤ E/l) (hy : 0 ≤ y - f.result Q)
    (h : level P Q η f ≤ (E + 2*(ε/8))/l) : x - y ≤ ε := by
  have hf := f.mass_nonneg
  have hp : 0 < η := by rw [hη]; positivity
  have hk : penalty η f.mass ≤ ε/8 := by
    refine (mul_le_mul_of_nonneg_left (sub_le_self (f.mass+1) (exp_pos _).le) hp.le).trans_eq ?_
    rw [hη]
    field_simp
  unfold level diff at h
  linarith only [hx,hy,h,hk,he,hε, div_le_self hE hl,
    div_le_self (show 0 ≤ E+2*(ε/8) by positivity) hl]

private theorem bounded_open_cells (p : Parameters) (f : Probe) (hl : 1 ≤ l) (hε : 0 < ε)
    (L : ℕ) :
    ∃ U : ℕ → Set State, (∀ n, IsOpen (U n)) ∧
      (∀ μ : State, (μ.mass : ℝ) < L → ∃ n, μ ∈ U n) ∧
      ∀ n x y, Possible.{v} p f l (U n) x → Possible.{v} p f l (U n) y → x-y ≤ ε := by
  have hδ : 0 < ε/8 := by positivity
  obtain ⟨T,ht,ht'⟩ := horizon hl hδ
  obtain ⟨B,hB,hb⟩ := uniform_bound.{v} p ht L
  have hf := f.mass_nonneg
  let η := ε/(8*(f.mass+1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨U,hu,hc,he⟩ := open_stability p hl (exp_pos (-l*T)).le
    (by positivity : 0 ≤ (T:ℝ)+B.toReal) hη hδ
  refine ⟨fun n => U n ∩ {μ | (μ.mass : ℝ) < L},
    fun n => (hu n).inter (isOpen_lt (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass) continuous_const),?_,?_⟩
  · intro μ hm
    obtain ⟨n,hn⟩ := hc μ
    exact ⟨n,hn,hm⟩
  intro n x y hx hy
  obtain ⟨Ω,m,P,F,ξ,X,u,hP,hF,hF',h,hs,rfl⟩ := hx
  obtain ⟨Δ,m',Q,G,ζ,Y,z,hQ,hG,hG',k,hs',rfl⟩ := hy
  have hm : Bounded ξ P L := ae_of_all _ fun ω => (hs ω).2.le
  have hm' : Bounded ζ Q L := ae_of_all _ fun ω => (hs' ω).2.le
  have hξ := h.paths.initial_measurable.mono (F.le _) le_rfl
  have hζ := k.paths.initial_measurable.mono (G.le _) le_rfl
  have hx := (h.paths.adapted T).mono (F.le _) le_rfl
  have hy := (k.paths.adapted T).mono (G.le _) le_rfl
  have : IsProbabilityMeasure (P.map ξ) := ⟨by rw [Measure.map_apply hξ .univ,preimage_univ,measure_univ]⟩
  have : IsProbabilityMeasure (Q.map ζ) := ⟨by rw [Measure.map_apply hζ .univ,preimage_univ,measure_univ]⟩
  have : IsProbabilityMeasure (P.map (X T)) := ⟨by rw [Measure.map_apply hx .univ,preimage_univ,measure_univ]⟩
  have : IsProbabilityMeasure (Q.map (Y T)) := ⟨by rw [Measure.map_apply hy .univ,preimage_univ,measure_univ]⟩
  have hl' := zero_lt_one.trans_le hl
  have hq := (p.hqa.trans_le p.ha').le
  have hj := p.hj.trans p.hjq.le
  refine cell_error f hl hε (η:=η) rfl (exp_pos _).le ht' (total_tail h.paths f hl T).2
    (total_tail k.paths f hl T).1 ?_
  exact he n (occupancy_mass h.paths hl T)
    (h.tilt.generator h.paths h.fixed p.ha p.ha' p.hj p.hjq.le hq (h.uniform_moments hm) ht hl')
    (k.tilt.generator k.paths k.fixed p.ha p.ha' p.hj p.hjq.le hq (k.uniform_moments hm') ht hl')
    (occupation_envelope h.paths h.fixed hl'.le hj hB (hb h hm))
    (occupation_envelope k.paths k.fixed hl'.le hj hB (hb k hm'))
    ((ae_map_iff hξ.aemeasurable (hu n).measurableSet).mpr (ae_of_all _ fun ω => (hs ω).1))
    ((ae_map_iff hζ.aemeasurable (hu n).measurableSet).mpr (ae_of_all _ fun ω => (hs' ω).1)) f

theorem open_cells (p : Parameters) (f : Probe) (hl : 1 ≤ l) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : ℕ → Set State, (∀ n, IsOpen (S n)) ∧ (∀ μ, ∃ n, μ ∈ S n) ∧
      ∀ n x y, Possible.{v} p f l (S n) x → Possible.{v} p f l (S n) y → x-y ≤ ε := by
  choose U hm hc he using bounded_open_cells.{v} p f hl hε
  let e := Nat.pairEquiv.symm
  refine ⟨fun n => U (e n).1 (e n).2,fun _ => hm _ _,?_,fun _ => he _ _⟩
  intro μ
  obtain ⟨k,hk⟩ := exists_nat_gt (μ.mass:ℝ)
  obtain ⟨n,hn⟩ := hc k μ hk
  exact ⟨e.symm (k,n),by simpa only [Equiv.apply_symm_apply]⟩


open ProbabilityTheory
abbrev Flow := ℝ≥0 → Kernel State State
def lap (K : Flow) (f : Probe) (μ : State) (s : ℝ) := f.result (K s.toNNReal μ)
def transform (K : Flow) (f : Probe) (l : ℝ) (μ : State) :=
  ∫ s in Ioi (0:ℝ), exp (-l*s) * lap K f μ s

def Realized (p : Parameters) (K : Flow) : Prop :=
  ∀ μ : State, ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (X : Paths.Process Ω) (u : Paths.Field Ω),
    IsProbabilityMeasure P ∧ F.IsComplete P ∧ F.IsRightContinuous ∧
    Evolution p P F (fun _ => μ) X u ∧ ∀ t, P.map (X t) = K t μ

theorem white_realized {γ : ℝ} (hg : 1/2 ≤ γ ∧ γ < 1) :
    Realized (Resolve.white γ hg) (whiteKernel.{0} hg) := by
  intro μ
  obtain ⟨S,m,P,p,F,c,r,W,X,u,h⟩ := Theory15.white_full.{0} hg μ
  exact ⟨S,m,P,F,X,u,p,c,r,white_evolution h,white_from_state h⟩

theorem jump_realized {γ : ℝ} (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1) :
    Realized (Resolve.jump a γ hg) (jumpKernel.{0} (b:=a) hg) := by
  intro μ
  obtain ⟨S,m,P,p,F,c,r,D,X,u,h⟩ := Theory15.jump_full.{0} (b:=a) hg μ
  exact ⟨S,m,P,F,X,u,p,c,r,jump_evolution h,jump_from_state h⟩

variable {K : Flow} {p : Parameters}

theorem lap_eq {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : State}
    (h : Evolution p P F (fun _ => μ) X u) (hx : ∀ t, P.map (X t) = K t μ)
    (f : Probe) (s : ℝ) :
    lap K f μ s = ∫ ω, f.test (X s.toNNReal ω) ∂P := by
  rw [lap,Probe.result,← hx]
  exact integral_map ((h.paths.adapted _).mono (F.le _) le_rfl).aemeasurable
    f.measurable.aestronglyMeasurable

theorem transform_possible (h : Realized p K) (f : Probe) (l : ℝ)
    {U : Set State} {μ : State} (hμ : μ ∈ U) :
    Possible.{0} p f l U (transform K f l μ) := by
  obtain ⟨Ω,m,P,F,X,u,hP,c,r,e,hx⟩ := h μ
  refine ⟨Ω,m,P,F,fun _ => μ,X,u,hP,c,r,e,fun _ => hμ,?_⟩
  unfold transform total
  simp_rw [lap_eq e hx]

theorem continuous_transform (h : Realized p K) (f : Probe) (hl : 1 ≤ l) :
    Continuous (transform K f l) := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨U,ho,hc,hb⟩ := open_cells.{0} p f hl (ε/2) (by positivity)
  obtain ⟨i,hi⟩ := hc μ
  filter_upwards [(ho i).mem_nhds hi] with ν hv
  have h1 := transform_possible h f l hi
  have h2 := transform_possible h f l hv
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hb i _ _ h1 h2,hb i _ _ h2 h1]

theorem lap_facts (h : Realized p K) (f : Probe) (μ : State) :
    Measurable (lap K f μ) ∧ (∀ s, |lap K f μ s| ≤ 1) ∧
    ∀ s, ContinuousWithinAt (lap K f μ) (Ici s) s := by
  obtain ⟨Ω,m,P,F,X,u,hP,c,r,e,hx⟩ := h μ
  have he : lap K f μ = marginal P X f.f := by
    funext s
    rw [lap,marginal,hx]
    rfl
  rw [he]
  exact ⟨marginal_measurable e.paths f.pos, marginal_bound e.paths f.pos,
    marginal_right e.paths f.pos⟩

end SHEUnified.Group11.Discount

namespace SHEUnified.Group11.Discount
open Unified.Resolve.Decode
variable {K : Flow} {p : Parameters}

/-- The averaging polynomial is fixed before varying the starting state. -/
theorem continuous_avg (h : Realized p K) (f : Probe) (a : ℝ) (n : ℕ) :
    Continuous (fun μ => avg a (lap K f μ) n) := by
  have he (μ) : avg a (lap K f μ) n =
      combine (poly a n) (fun k => transform K f (k+1) μ) := by
    obtain ⟨hm,hb,_⟩ := lap_facts h f μ
    rw [avg_eq a hm (fun s => by simpa only [Real.norm_eq_abs] using hb s)]
    congr 1
    funext k
    rw [moment, integral_ν,transform]
    apply integral_congr_ae
    filter_upwards with s
    simp only [x,← exp_natCast_mul]
    rw [show -((k:ℝ)+1)*s = -s + k*(-s) by ring,exp_add]
    ring
  simp_rw [he,combine]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul
    (continuous_transform h f (l:=(k:ℝ)+1) (by simp))

private lemma local_int {Y : ℝ → ℝ} (hm : Measurable Y) (hb : ∀ s, |Y s| ≤ 1)
    (a : ℝ) (n : ℕ) :
    IntegrableOn (fun s => exp (a-s) * Y s) (Ioc a (a+step n)) := by
  refine (integrable_const (μ:=volume.restrict (Ioc a (a+step n))) (1:ℝ)).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (exp_le_one_iff.mpr (sub_nonpos.mpr hs.1.le))).trans (hb s)

private lemma gap_on_window {a δ : ℝ} {n : ℕ} {Y Z : ℝ → ℝ}
    (ha : 0 < a) (hs : step n ≤ 1/2) (hd : 0 < δ)
    (hY : Measurable Y) (hb : ∀ s, |Y s| ≤ 1)
    (hZ : Measurable Z) (hc : ∀ s, |Z s| ≤ 1)
    (hgap : ∀ s ∈ Ioc a (a+step n), Y s + δ ≤ Z s) :
    δ/2 ≤ means a Z n - means a Y n := by
  have h1 := local_int hY hb a n
  have h2 := local_int hZ hc a n
  rw [means_eq ha, means_eq ha,← sub_div,le_div_iff₀ (step_pos n),← integral_sub h2 h1]
  have he : (∫ _s in Ioc a (a+step n), δ/2) = δ/2 * step n := by
    rw [setIntegral_const,Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left
      (step_pos n).le,smul_eq_mul,mul_comm]
  rw [← he]
  refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (h2.sub h1)
    measurableSet_Ioc ?_
  intro s hw
  have hh : 1/2 ≤ exp (a-s) := by linarith [add_one_le_exp (a-s),hw.2]
  rw [← mul_sub]
  exact (show δ/2 = (1/2:ℝ)*δ by ring).trans_le
    (mul_le_mul hh (by linarith [hgap s hw]) hd.le (exp_pos _).le)

private lemma means_near (h : Realized p K) (f : Probe) (μ : State)
    {δ : ℝ} (hd : 0 < δ) (a : ℝ) {n : ℕ} (hs : step n < δ) :
    ∀ᶠ ν in 𝓝 μ, |means a (lap K f ν) n - means a (lap K f μ) n| < 3*δ := by
  have hv (ν) : |means a (lap K f ν) n - avg a (lap K f ν) n| ≤ step n := by
    obtain ⟨hm,hb,_⟩ := lap_facts h f ν
    simpa only [Real.norm_eq_abs] using approx_bound hm
      (fun s => by simpa only [Real.norm_eq_abs] using hb s) a n
  filter_upwards [Metric.tendsto_nhds.mp ((continuous_avg h f a n).tendsto μ) δ hd] with ν hn
  rw [Real.dist_eq,abs_lt] at hn
  rw [abs_lt]
  constructor <;> linarith [(abs_le.mp (hv μ)).1,(abs_le.mp (hv μ)).2,
    (abs_le.mp (hv ν)).1,(abs_le.mp (hv ν)).2,hn.1,hn.2]

/-- An upper or lower discrepancy at the evaluation time would persist
on a right or left averaging window. Only a one-sided time estimate for
nearby starts is needed. -/
theorem fixed_of_windows (h : Realized p K) (f : Probe) {t : ℝ} (ht : 0 < t) (μ : State)
    (hc : ContinuousAt (lap K f μ) t)
    (hs : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ ν in 𝓝 μ,
      ∀ a b : ℝ, 0 < a → a ≤ b → b-a < η → lap K f ν a ≤ lap K f ν b + δ) :
    ContinuousAt (fun ν => lap K f ν t) μ := by
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η,hη,hu⟩ := hs (ε/4) (by positivity)
  obtain ⟨r,hr,hh⟩ := Metric.continuousAt_iff.mp hc (ε/4) (by positivity)
  have hstep : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn,hη',hr',ht',hs'⟩ :=
    ((hstep.eventually (gt_mem_nhds (by positivity : 0 < ε/16))).and
      ((hstep.eventually (gt_mem_nhds hη)).and
       ((hstep.eventually (gt_mem_nhds hr)).and
        ((hstep.eventually (gt_mem_nhds ht)).and
          (hstep.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))))))).exists
  change step n < ε/16 at hn
  change step n < η at hη'
  change step n < r at hr'
  change step n < t at ht'
  change step n < 1/2 at hs'
  have hp : 0 < t-step n := sub_pos.mpr ht'
  filter_upwards [hu,means_near h f μ (by positivity : 0 < ε/16) t hn,
    means_near h f μ (by positivity : 0 < ε/16) (t-step n) hn] with ν hv hR hL
  obtain ⟨hm,hb,_⟩ := lap_facts h f μ
  obtain ⟨hm',hb',_⟩ := lap_facts h f ν
  rw [Real.dist_eq,abs_lt]
  constructor
  · by_contra! hl
    have g := gap_on_window hp hs'.le (by positivity : 0 < ε/2) hm' hb' hm hb (by
      intro s hsw
      rw [sub_add_cancel] at hsw
      have hx := hv s t (hp.trans hsw.1) hsw.2 (by linarith [hsw.1])
      have hd : dist s t < r := by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hsw.2)]
        linarith [hsw.1]
      have he := hh hd
      rw [Real.dist_eq,abs_lt] at he
      linarith [he.1])
    linarith [(abs_lt.mp hL).1]
  · by_contra! hu'
    have g := gap_on_window ht hs'.le (by positivity : 0 < ε/2) hm hb hm' hb' (by
      intro s hsw
      have hx := hv t s ht hsw.1.le (by linarith [hsw.2])
      have hd : dist s t < r := by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hsw.1.le)]
        linarith [hsw.2]
      have he := hh hd
      rw [Real.dist_eq,abs_lt] at he
      linarith [he.2])
    linarith [(abs_lt.mp hR).2]

end SHEUnified.Group11.Discount

namespace SHEUnified.Group11.Discount
open SheTheorem Unified.Shift Unified.Gaussian SHEClosed.Actual ProbabilityTheory CriticalGeometry
variable {K : Flow} {p : Parameters}
local instance finiteStateBorel : BorelSpace State := Theory15.stateBorel

/-- The law of the deterministic-time state has the heat first moment.
Both identities are at the level of integrable real functions. -/
structure Moments (μ : State) (h : ℝ≥0) (Q : Measure State) : Prop where
  mass_int : Integrable (fun ν : State => (ν.mass : ℝ)) Q
  mass_eq : (∫ ν, (ν.mass : ℝ) ∂Q) = (μ.mass : ℝ)
  test_int : ∀ f : Probe, Integrable (fun ν => pair ν f.f) Q
  test_eq : ∀ f : Probe, (∫ ν, pair ν f.f ∂Q) = pair μ (Mild.heat f.f h)

section
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {k γ : ℝ} {μ : State} {T : ℝ≥0} {qs : Set ℝ} {C : ℝ → ℝ}

theorem moments_of_density (ad : Adapted F X) (ht : 0 < T)
    (est : ∀ x, TerminalResult P X μ ht x k γ qs C)
    (hd : ∀ᵐ w ∂P, (X T w : Measure ℝ) = Paths.densityMeasure (fun x => profile X ht x w)) :
    Moments μ T (P.map (X T)) := by
  have mx := ((ad T).mono (F.le _) le_rfl).aemeasurable (μ:=P)
  have mm : Measurable (fun ν : State => (ν.mass : ℝ)) :=
    (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).measurable
  have mass := CriticalGeometry.profileMass ad ht est hd
  have me (ν : State) : (ν:Measure ℝ).real univ = (ν.mass:ℝ) := by
    rw [Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
  simp_rw [me] at mass
  have p : Measurable (Function.uncurry (profile X ht)) :=
    (profile_measurable ad ht).mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  have h : Measurable (fun z : ℝ × Ω => (profile X ht z.1 z.2 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp p
  have j : Integrable (fun z : ℝ × Ω => (profile X ht z.1 z.2 : ℝ)) (volume.prod P) := by
    refine ⟨h.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rw [lintegral_prod _ h.eNorm.aemeasurable]
    simp_rw [fun x => mean_norm (est x).integrable (fun _ => NNReal.coe_nonneg _) (est x).mean]
    exact (mean_mass μ ht).lt_top
  have aux (f : Probe) : Integrable (fun w => pair (X T w) f.f) P ∧
      (∫ w, pair (X T w) f.f ∂P) = pair μ (Mild.heat f.f T) := by
    have ji := j.mul_bdd (f.f.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun z => f.f.norm_coe_le_norm z.1)
    have e : (fun w => pair (X T w) f.f) =ᵐ[P]
        fun w => ∫ x, (profile X ht x w : ℝ) * f.f x := by
      filter_upwards [hd] with w ew
      have ms := p.comp (measurable_prodMk_right (α:=ℝ) (y:=w))
      simp only [Function.uncurry,Function.comp_def] at ms
      rw [pair,ew,Paths.densityMeasure,integral_withDensity_eq_integral_smul ms]
      simp only [NNReal.smul_def,smul_eq_mul]
    refine ⟨ji.integral_prod_right.congr e.symm,?_⟩
    rw [integral_congr_ae e,← integral_integral_swap
      (f:=fun x w => (profile X ht x w : ℝ) * f.f x) ji]
    simp_rw [integral_mul_const,(est _).mean]
    exact Mild.pair_heat μ f.f (NNReal.coe_pos.mpr ht)
  refine ⟨(integrable_map_measure mm.aestronglyMeasurable mx).mpr mass.1,
    (integral_map mx mm.aestronglyMeasurable).trans mass.2,fun f => ?_,fun f => ?_⟩
  · exact (integrable_map_measure f.pair_measurable.aestronglyMeasurable mx).mpr (aux f).1
  · exact (integral_map mx f.pair_measurable.aestronglyMeasurable).trans (aux f).2

theorem at_time (h : Evolution p P F (fun _ => μ) X u)
    (hx : ∀ t, P.map (X t) = K t μ)
    (f : Probe) (s : ℝ) (hc : ∀ᵐ ω ∂P, ContinuousAt (fun t => X t ω) s.toNNReal) :
    ContinuousAt (lap K f μ) s := by
  have cf : Continuous f.test :=
    Real.continuous_exp.comp (FiniteMeasure.continuous_integral_of_continuous_of_norm_le
      ‖f.f‖ f.f.continuous f.f.norm_coe_le_norm).neg
  rw [ContinuousAt,show lap K f μ = _ from funext (lap_eq h hx f)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun t =>
      (f.measurable.comp ((h.paths.adapted t.toNNReal).mono
        (F.le _) le_rfl)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => f.norm_bound _) (integrable_const _) ?_
  filter_upwards [hc] with ω hw
  exact (cf.tendsto _).comp (hw.tendsto.comp (continuous_real_toNNReal.tendsto s))

end

def Bound (f : Probe) : Prop :=
  ∃ B : ℝ, ∀ x y : ℝ, ‖f.f y - f.f x‖ ≤ B * ‖y-x‖

theorem smooth_bound (f : Probe) (hf : IsTest f.f) : Bound f := by
  obtain ⟨B,hB⟩ := hf.2.deriv.exists_bound_of_continuous
    (hf.1.continuous_deriv (by simp))
  exact ⟨B,fun x y =>
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hf.1.differentiable (by simp)) z) (fun z _ => hB z)
      (mem_univ x) (mem_univ y)⟩


/-- The spatial gradient bound is used only for the one-sided estimate
in time. The transformed law comparisons above apply to all probes. -/
theorem heat_error (f : Probe) (hf : Bound f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ∀ μ : State,
      |pair μ f.f - pair μ (Mild.heat f.f t)| ≤ C * sqrt t * μ.mass := by
  obtain ⟨B,hB⟩ := hf
  have b : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0 1)
  let J := gaussianReal 0 1
  have ij : Integrable (fun z : ℝ => ‖z‖) J :=
    ((memLp_id_gaussianReal' (μ:=0) (v:=1) 1 ENNReal.one_ne_top).integrable le_rfl).norm
  let C := B * ∫ z, ‖z‖ ∂J
  refine ⟨C,mul_nonneg b (integral_nonneg (fun _ => norm_nonneg _)),fun t μ => ?_⟩
  have hg (x : ℝ) : ‖f.f x - Mild.heat f.f t x‖ ≤ C * sqrt t := by
    have ih : Integrable (fun z => f.f (sqrt t * z + x)) J :=
      .of_bound (f.f.continuous.comp (by fun_prop)).aestronglyMeasurable ‖f.f‖
        (ae_of_all _ fun _ => f.f.norm_coe_le_norm _)
    have hi := ij.const_mul (B * sqrt t)
    have he : (∫ _ : ℝ, f.f x ∂J) = f.f x := by simp [J]
    unfold Mild.heat
    rw [← he,← integral_sub (integrable_const _) ih]
    refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
    · filter_upwards with z
      rw [norm_sub_rev]
      refine (hB x (sqrt t * z + x)).trans_eq ?_
      rw [add_sub_cancel_right,norm_mul,Real.norm_of_nonneg (sqrt_nonneg t),mul_assoc]
    · rw [integral_const_mul]
      unfold C
      ring
  have i1 : Integrable f.f (μ:Measure ℝ) :=
    .of_bound f.f.continuous.aestronglyMeasurable _ (ae_of_all _ f.f.norm_coe_le_norm)
  have i2 : Integrable (Mild.heat f.f t) (μ:Measure ℝ) :=
    .of_bound ((Mild.heat_cont f.f).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      _ (ae_of_all _ (Mild.heat_bound f.f t))
  unfold pair
  rw [← integral_sub i1 i2,← Real.norm_eq_abs]
  exact Clock.pairing_bound hg μ

/-- Integrating the tangent line for exp needs only the first moment. -/
theorem tangent (f : Probe) {μ : State} {t : ℝ≥0} {Q : Measure State}
    [IsProbabilityMeasure Q] (h : Moments μ t Q) :
    exp (-pair μ (Mild.heat f.f t)) ≤ f.result Q := by
  let c := pair μ (Mild.heat f.f t)
  have hj := (integrable_const (μ:=Q) (c+1)).sub (h.test_int f)
  have he : (∫ ν, exp (-c) * ((c+1)-pair ν f.f) ∂Q) = exp (-c) := by
    rw [integral_const_mul,integral_sub (integrable_const _) (h.test_int f),h.test_eq]
    simp [c]
  change exp (-c) ≤ ∫ ν, f.test ν ∂Q
  rw [← he]
  refine integral_mono (hj.const_mul _) (f.integrable _) ?_
  intro ν
  have hx := mul_le_mul_of_nonneg_left (add_one_le_exp (c-pair ν f.f)) (exp_pos (-c)).le
  rw [← exp_add,show -c + (c - pair ν f.f) = -pair ν f.f by ring,
    show c-pair ν f.f+1 = c+1-pair ν f.f by ring] at hx
  exact hx

theorem one_sided [∀ t, IsMarkovKernel (K t)]
    (ck : ∀ μ t s, K (t+s) μ = (K t μ).bind (K s))
    (hm : ∀ μ t, 0 < t → Moments μ t (K t μ))
    (f : Probe) (hf : Bound f) (μ : State) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ ν in 𝓝 μ,
      ∀ a b : ℝ, 0 < a → a ≤ b → b-a < η → lap K f ν a ≤ lap K f ν b + δ := by
  obtain ⟨C,hC,e⟩ := heat_error f hf
  intro δ hd
  let B := (μ.mass:ℝ) + 1
  have mb : ∀ᶠ ν : State in 𝓝 μ, (ν.mass : ℝ) < B :=
    ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto μ).eventually
      (gt_mem_nhds (by change (μ.mass:ℝ) < (μ.mass:ℝ)+1; linarith))
  have hlim : Tendsto (fun s : ℝ => C * sqrt s * B) (𝓝 0) (𝓝 0) := by
    simpa using ((show Continuous (fun s : ℝ => C * sqrt s * B) by fun_prop).tendsto 0)
  obtain ⟨η,hη,hy⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually (gt_mem_nhds hd))
  refine ⟨η,hη,?_⟩
  filter_upwards [mb] with ν hv
  intro a b ha hab he
  rcases hab.eq_or_lt with rfl|hab
  · exact le_add_of_nonneg_right hd.le
  let s := (b-a).toNNReal
  let t := a.toNNReal
  have ps : 0 < s := Real.toNNReal_pos.mpr (sub_pos.mpr hab)
  have pt : 0 < t := Real.toNNReal_pos.mpr ha
  have es : (s:ℝ) = b-a := Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)
  have esum : b.toNNReal = t+s := by
    apply NNReal.eq
    rw [NNReal.coe_add,es,Real.coe_toNNReal _ (ha.trans hab).le,
      show (t:ℝ) = a from Real.coe_toNNReal _ ha.le]
    ring
  let A := C * sqrt s
  have hA : A * (ν.mass:ℝ) ≤ δ := by
    refine (mul_le_mul_of_nonneg_left hv.le (mul_nonneg hC (sqrt_nonneg _))).trans ?_
    have he' : dist (s:ℝ) 0 < η := by
      rw [es,Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr hab.le)]
      exact he
    exact le_of_lt (hy he')
  have g := hm ν t pt
  have ck' : K b.toNNReal ν = (K s ∘ₖ K t) ν := by
    rw [esum,ck,Kernel.comp_apply]
  have ji := f.integrable ((K s ∘ₖ K t) ν)
  unfold lap Probe.result
  rw [ck',Kernel.integral_comp ji]
  refine le_trans (b:=∫ ξ, (∫ ζ, f.test ζ ∂K s ξ) + A * (ξ.mass:ℝ) ∂K t ν) ?_ ?_
  · refine integral_mono (f.integrable _) (ji.integral_comp.add (g.mass_int.const_mul A)) ?_
    intro ξ
    have ha' := tangent f (hm ξ s ps)
    have he' := (Cover.exp_one (y:=pair ξ (Mild.heat f.f s)) (f.pair_nonneg ξ)).trans (e s ξ)
    change f.test ξ - exp (-pair ξ (Mild.heat f.f s)) ≤ A * (ξ.mass:ℝ) at he'
    unfold Probe.result at ha'
    linarith only [ha',he']
  · rw [integral_add ji.integral_comp (g.mass_int.const_mul A),integral_const_mul,g.mass_eq]
    exact add_le_add le_rfl hA

section
variable {γ : ℝ} {a : Stable.Index} {t : ℝ}
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : State}
    {W : WhiteNoise P F} {D : Stable.MarkedPRM a P F}

/-- Reconstruct the weak data without adding a nonzero assumption. -/
theorem as_white (h : WhiteStart W γ (fun _ => μ) X u) : Gaussian.WeakSolution W γ μ X u := by
  refine ⟨h.1.admissible,(h.1.paths.deterministic h.2).weakData,?_⟩
  intro f ht
  obtain ⟨hl,he⟩ := h.1.equation f ht
  exact ⟨he.exists.choose_spec.1,hl,he.mono fun _ hw => hw.2⟩

theorem as_jump (h : JumpStart D γ (fun _ => μ) X u) : Stable.LocalWeakSolution D γ μ X u := by
  refine ⟨h.1.admissible,(h.1.paths.deterministic h.2).weakData,?_⟩
  intro f ht
  obtain ⟨I,hi,he⟩ := h.1.equation f ht
  exact ⟨he.exists.choose_spec.1,I,hi,he.mono fun _ hw => hw.2⟩

theorem white_moments (hg : 1/2 ≤ γ ∧ γ < 1) (ν : State) (s : ℝ≥0) (hs : 0 < s) :
    Moments ν s (whiteKernel.{0} hg s ν) := by
  obtain ⟨S,l,Q,p,G,c,r,V,Y,z,g⟩ := Theory15.white_full.{0} hg ν
  have w := as_white g
  rw [← white_from_state g]
  exact moments_of_density w.paths.adapted hs (fun x => ((gaussian_terminal w hs).2 x).1)
    (gaussian_density w hs)

theorem jump_moments (hg : 1/a.val ≤ γ ∧ γ < 1) (ν : State) (s : ℝ≥0) (hs : 0 < s) :
    Moments ν s (jumpKernel.{0} (b:=a) hg s ν) := by
  obtain ⟨S,l,Q,p,G,c,r,V,Y,z,g⟩ := Theory15.jump_full.{0} (b:=a) hg ν
  have w := as_jump g
  rw [← jump_from_state g]
  exact moments_of_density w.paths.adapted hs (fun x => ((stable_terminal w hs).2 x).1)
    (stable_density w hs)

theorem white_lipschitz (hg : 1/2 ≤ γ ∧ γ < 1) (ht : 0 < t) (f : Probe) (hf : Bound f) :
    Continuous (fun ν => f.result (whiteKernel.{0} hg t.toNNReal ν)) := by
  have ck : ∀ ν s r, whiteKernel.{0} hg (s+r) ν =
      (whiteKernel.{0} hg s ν).bind (whiteKernel.{0} hg r) := by
    intro ν s r
    obtain ⟨S,l,Q,p,G,c,d,V,Y,z,g⟩ := Theory15.white_full.{0} hg ν
    exact white_chapman g s r
  apply continuous_iff_continuousAt.mpr
  intro ν
  refine fixed_of_windows (white_realized hg) f ht ν ?_ (one_sided ck (white_moments hg) f hf ν)
  obtain ⟨S,l,Q,p,G,c,r,V,Y,z,g⟩ := Theory15.white_full.{0} hg ν
  exact at_time (white_evolution g) (white_from_state g) f t
    ((g.1.paths.gaussian rfl).mono fun _ hw => hw.continuousAt)

theorem jump_lipschitz (hg : 1/a.val ≤ γ ∧ γ < 1) (ht : 0 < t) (f : Probe) (hf : Bound f) :
    Continuous (fun ν => f.result (jumpKernel.{0} (b:=a) hg t.toNNReal ν)) := by
  let K := jumpKernel.{0} (b:=a) hg
  have ck : ∀ ν s r, K (s+r) ν = (K s ν).bind (K r) := by
    intro ν s r
    obtain ⟨S,l,Q,p,G,c,d,V,Y,z,g⟩ := Theory15.jump_full.{0} (b:=a) hg ν
    exact jump_chapman g s r
  apply continuous_iff_continuousAt.mpr
  intro ν
  refine fixed_of_windows (jump_realized a hg) f ht ν ?_
    (one_sided (K:=K) ck (jump_moments (a:=a) hg) f hf ν)
  obtain ⟨S,l,Q,p,G,c,r,V,Y,z,g⟩ := Theory15.jump_full.{0} (b:=a) hg ν
  apply at_time (jump_evolution g) (jump_from_state g) f t
  filter_upwards [g.1.paths.cadlag,stable_left (as_jump g) (Real.toNNReal_pos.mpr ht)]
    with ω hw hl
  exact continuousAt_iff_continuous_left'_right'.mpr ⟨hl,hw.isRightContinuous _⟩

theorem white_fixed (hg : 1/2 ≤ γ ∧ γ < 1) (ht : 0 < t) (f : Probe) (hf : IsTest f.f) :
    Continuous (fun ν => f.result (whiteKernel.{0} hg t.toNNReal ν)) :=
  white_lipschitz hg ht f (smooth_bound f hf)

theorem jump_fixed (hg : 1/a.val ≤ γ ∧ γ < 1) (ht : 0 < t) (f : Probe) (hf : IsTest f.f) :
    Continuous (fun ν => f.result (jumpKernel.{0} (b:=a) hg t.toNNReal ν)) :=
  jump_lipschitz (a:=a) hg ht f (smooth_bound f hf)

end
end SHEUnified.Group11.Discount
