import L13Split14

/- A past L² coefficient on one time interval, read on the given white noise.
The finite approximants have the same two representatives as event_read.
Only the input needs a domination argument. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.StabilityB.Bridge
open OrderChain.Smooth (Frame)
open OrderChain.Coordinate (inc slab basisField event_read window_ext)
set_option maxHeartbeats 1400000

namespace Step09

private theorem tensor {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → ℝ} {g : β → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : α × β => f p.1 * g p.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq
    (hf.aemeasurable.comp_fst.mul hg.aemeasurable.comp_snd).aestronglyMeasurable).2
  have h := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf).mul_prod
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg)
  simpa only [Pi.mul_apply,mul_pow] using h

/-- One finite sum applies to both sides of the white noise isometry,
even though they live on different spaces. -/
private theorem finite_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : SimpleFunc ℝ ℝ) (u v : α → ℝ) (x : ↥(g.range) → Lp ℝ 2 μ)
    (hx : ∀ c, (x c : α → ℝ) =ᵐ[μ] {p | g (u p) = c.val}.indicator v) :
    ⇑(∑ c : ↥(g.range), c.val • x c) =ᵐ[μ] fun p => g (u p) * v p := by
  classical
  refine (Lp.coeFn_fun_finsetSum Finset.univ (fun c : ↥(g.range) => c.val • x c)).trans ?_
  filter_upwards [ae_all_iff.mpr hx,ae_all_iff.mpr fun c : ↥(g.range) =>
    Lp.coeFn_smul c.val (x c)] with p h e
  let b : ↥(g.range) := ⟨g (u p),g.mem_range_self _⟩
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · rw [e b,Pi.smul_apply,h b,indicator_of_mem (show p ∈ {q | g (u q) = b.val} from rfl)]; rfl
  · intro c _ hc
    have hn : p ∉ {q | g (u q) = c.val} := by
      intro he
      exact hc (Subtype.ext (show g (u p) = c.val from he).symm)
    rw [e c,Pi.smul_apply,h c,indicator_of_notMem hn,smul_zero]

/-- With a factor-two bound the squared error is bounded by nine
times the limiting square. The ambient measure need not be finite. -/
private theorem dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {g : ℕ → α → ℝ} (hf : MemLp f 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (bd : ∀ n p, ‖g n p‖ ≤ ‖f p‖ + ‖f p‖)
    (lim : ∀ p, Tendsto (fun n => g n p) atTop (𝓝 (f p))) :
    Tendsto (fun n => (hg n).toLp _) atTop (𝓝 (hf.toLp _)) := by
  have hi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  have hsq : Tendsto (fun n => ∫ p, (g n p - f p)^2 ∂μ) atTop (𝓝 0) := by
    convert tendsto_integral_of_dominated_convergence (μ:=μ) (f:=fun _ => (0:ℝ))
      (F:=fun n p => (g n p - f p)^2) (fun p => 9 * f p ^ 2)
      (fun n => (((hg n).sub hf).aestronglyMeasurable.pow 2))
      (hi.const_mul 9) ?_ ?_ using 1 <;> try simp
    · intro n
      filter_upwards with p
      have e : ‖g n p - f p‖ ≤ 3 * ‖f p‖ := by
        linarith [norm_sub_le (g n p) (f p),bd n p]
      rw [← sq_abs (g n p - f p),← Real.norm_eq_abs]
      refine (pow_le_pow_left₀ (norm_nonneg _) e 2).trans_eq ?_
      rw [mul_pow,Real.norm_eq_abs,sq_abs]
      norm_num
    · filter_upwards with p
      simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] using
        (((lim p).sub (tendsto_const_nhds (x:=f p))).pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simp only [Real.sqrt_zero] at hs
  apply hs.congr
  intro n
  have hh : ‖(hg n).toLp (g n) - hf.toLp f‖ ^ 2 = ∫ p, (g n p - f p)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← MemLp.toLp_sub]
    apply integral_congr_ae
    filter_upwards [((hg n).sub hf).coeFn_toLp] with p hp
    simp [hp,sq]
  change Real.sqrt (∫ p, (g n p - f p)^2 ∂μ) = _
  rw [← hh,Real.sqrt_sq (norm_nonneg _)]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P]

private theorem input_mem (a : Frame) (i : Fin a.width) (s t : ℝ≥0)
    {d : Ω → ℝ} (hd : MemLp d 2 P) :
    MemLp (fun p : ℝ × Ω × ℝ => d p.2.1 * zeroExtendField (slab a i s t) p)
      2 (volume.prod (P.prod volume)) := by
  have hI : MemLp ((Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => (1:ℝ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1
      (.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  refine (tensor hI (tensor hd (a.mem i))).ae_eq ?_
  filter_upwards with p
  rcases p with ⟨r,ω,y⟩
  change (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => (1:ℝ)) r * (d ω * a.e i y) =
    d ω * zeroExtendField (timeWindow s t (basisField a i)) (r,ω,y)
  rw [window_ext]
  by_cases hr : r ∈ Ioc (s:ℝ) (t:ℝ)
  · rw [indicator_of_mem hr,ite_eq_left hr,one_mul]
  · rw [indicator_of_notMem hr,ite_eq_right hr,zero_mul,mul_zero]

variable [F.IsComplete P] [F.IsRightContinuous]

private theorem simple_step (a : Frame) (W : WhiteNoise P F)
    (i : Fin a.width) {s t : ℝ≥0} (hst : s ≤ t) {d : Ω → ℝ}
    (hd : Measurable[F s] d) (g : SimpleFunc ℝ ℝ) :
    ∃ z : (elementarySubspace P F).topologicalClosure,
      (z.val : ℝ × Ω × ℝ → ℝ) =ᵐ[volume.prod (P.prod volume)]
        (fun p => g (d p.2.1) * zeroExtendField (slab a i s t) p) ∧
      ⇑(closureIntegral W z) =ᵐ[P] (fun ω => g (d ω) * inc a W i s t ω) := by
  classical
  have hA (c : ↥(g.range)) : MeasurableSet[F s] {ω | g (d ω) = c.val} :=
    measurableSet_eq_fun (g.measurable.comp hd) measurable_const
  choose x hx hy using fun c => event_read a W i hst (hA c)
  let X := ∑ c : ↥(g.range), c.val • x c
  refine ⟨X,?_,?_⟩
  · have e : X.val = ∑ c : ↥(g.range), c.val • (x c).val := by
      simp only [X,Submodule.coe_sum,Submodule.coe_smul_of_tower]
    rw [e]
    exact finite_sum g (fun p : ℝ × Ω × ℝ => d p.2.1)
      (zeroExtendField (slab a i s t)) (fun c => (x c).val) hx
  · have e : closureIntegral W X = ∑ c : ↥(g.range), c.val • closureIntegral W (x c) := by
      simp only [X,map_sum,map_smul]
    rw [e]
    exact finite_sum g d (inc a W i s t) (fun c => closureIntegral W (x c)) hy

end Step09

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

open Step09 in
theorem randomStep (a : Frame) (W : WhiteNoise P F) : RandomStep a W := by
  intro i s t hst d hd h2
  let q (n : ℕ) := SimpleFunc.approxOn (id : ℝ → ℝ) measurable_id univ 0 (mem_univ _) n
  have hq (n : ℕ) (x : ℝ) : ‖q n x‖ ≤ ‖x‖ + ‖x‖ :=
    SimpleFunc.norm_approxOn_zero_le measurable_id (mem_univ (0:ℝ)) x n
  have hlim (x : ℝ) : Tendsto (fun n => q n x) atTop (𝓝 x) :=
    SimpleFunc.tendsto_approxOn measurable_id (mem_univ (0:ℝ)) (subset_closure (mem_univ _))
  choose z hz hy using fun n => simple_step a W i hst hd (q n)
  let b : ℝ × Ω × ℝ → ℝ := zeroExtendField (slab a i s t)
  let f := fun p : ℝ × Ω × ℝ => d p.2.1 * b p
  let g := fun (n : ℕ) (p : ℝ × Ω × ℝ) => q n (d p.2.1) * b p
  have hf : MemLp f 2 (volume.prod (P.prod volume)) := input_mem a i s t h2
  have hg (n : ℕ) : MemLp (g n) 2 (volume.prod (P.prod volume)) :=
    (Lp.memLp (z n).val).ae_eq (hz n)
  have bd (n : ℕ) (p : ℝ × Ω × ℝ) : ‖g n p‖ ≤ ‖f p‖ + ‖f p‖ := by
    simp only [f,g,norm_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (hq n _) (norm_nonneg _)
  have lim : Tendsto (fun n => (z n).val) atTop (𝓝 (hf.toLp f)) := by
    refine (dominated hf hg bd (fun p => (hlim (d p.2.1)).mul_const (b p))).congr ?_
    intro n
    exact Lp.ext ((hg n).coeFn_toLp.trans (hz n).symm)
  let x : (elementarySubspace P F).topologicalClosure :=
    ⟨_,(Submodule.isClosed_topologicalClosure _).mem_of_tendsto lim
      (.of_forall fun n => (z n).property)⟩
  have hx : Tendsto z atTop (𝓝 x) := tendsto_subtype_rng.mpr lim
  refine ⟨x,hf.coeFn_toLp,?_⟩
  obtain ⟨k,hk,hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((closureIntegral W).continuous.tendsto x).comp hx)).exists_seq_tendsto_ae
  filter_upwards [hae,ae_all_iff.mpr hy] with ω hw he
  exact tendsto_nhds_unique hw ((((hlim (d ω)).mul_const (inc a W i s t ω)).comp
    hk.tendsto_atTop).congr fun n => (he (k n)).symm)

end OrderChain.StabilityB.Bridge

#check @OrderChain.StabilityB.Bridge.randomStep
#print axioms OrderChain.StabilityB.Bridge.randomStep
