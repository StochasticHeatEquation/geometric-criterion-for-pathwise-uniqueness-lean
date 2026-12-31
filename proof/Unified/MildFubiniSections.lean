import Unified.MildFubiniLp

/-! Strong measurability of L² sections without any countable generation
assumption on the sample space. The rectangle induction follows the L¹
conditional-expectation argument in Unified.Conditional. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Parametric

variable {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    {μ : Measure A} {V W : Z × A → ℝ}

private def Realized (μ : Measure A) (V : Z × A → ℝ) :=
  ∃ X : Z → Lp ℝ 2 μ, StronglyMeasurable X ∧ ∀ z, (fun x ↦ V (z,x)) =ᵐ[μ] X z

private theorem Realized.add (h : Realized μ V) (k : Realized μ W) : Realized μ (V+W) := by
  obtain ⟨X,hX,eX⟩ := h
  obtain ⟨Y,hY,eY⟩ := k
  exact ⟨_,hX.add hY,fun z ↦ ((eX z).add (eY z)).trans (Lp.coeFn_add _ _).symm⟩

private theorem Realized.sub (h : Realized μ V) (k : Realized μ W) : Realized μ (V-W) := by
  obtain ⟨X,hX,eX⟩ := h
  obtain ⟨Y,hY,eY⟩ := k
  exact ⟨_,hX.sub hY,fun z ↦ ((eX z).sub (eY z)).trans (Lp.coeFn_sub _ _).symm⟩

private theorem Realized.limit {U : ℕ → Z × A → ℝ}
    (h : ∀ n, Realized μ (U n)) (hv : ∀ z, MemLp (fun x ↦ V (z,x)) 2 μ)
    (hb : ∀ z, ∃ b : A → ℝ, Integrable b μ ∧ ∀ n x, (U n (z,x) - V (z,x))^2 ≤ b x)
    (hl : ∀ p, Tendsto (fun n ↦ U n p) atTop (𝓝 (V p))) : Realized μ V := by
  choose X hm he using h
  let Y := fun z ↦ (hv z).toLp _
  refine ⟨Y,stronglyMeasurable_of_tendsto atTop hm (tendsto_pi_nhds.mpr fun z ↦ ?_),
    fun z ↦ (hv z).coeFn_toLp.symm⟩
  obtain ⟨b,hi,hb⟩ := hb z
  let d := fun n x ↦ (U n (z,x) - V (z,x))^2
  have ht : Tendsto (fun n ↦ ∫ x, d n x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero A ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence b
      (fun n ↦ (((Lp.memLp (X n z)).ae_eq (he n z).symm).sub (hv z)).integrable_sq.1)
      hi (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hb n x
    · simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using!
        ((hl (z,x)).sub (tendsto_const_nhds (x := V (z,x)))).pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  simp only [Real.sqrt_zero] at hs
  apply hs.congr
  intro n
  have heq : ‖X n z - Y z‖^2 = ∫ x, d n x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (X n z) (Y z),he n z,(hv z).coeFn_toLp] with x hx h1 h2
    simp only [hx,Pi.sub_apply,Y,h2,← h1,d,Real.inner_apply,sq]
  exact (congrArg Real.sqrt heq.symm).trans (Real.sqrt_sq (norm_nonneg _))

private theorem rectangles {s : Set A} (hs : MeasurableSet s) (hμ : μ s ≠ ∞)
    (c : ℝ) (E : Set (Z × A)) (hE : MeasurableSet E) :
    Realized μ (fun p ↦ s.indicator (fun x ↦ E.indicator (fun _ ↦ c) (p.1,x)) p.2) := by
  let g := fun B : Set (Z × A) ↦ fun p : Z × A ↦
    s.indicator (fun x ↦ B.indicator (fun _ ↦ c) (p.1,x)) p.2
  have hc := memLp_indicator_const 2 hs.nullMeasurableSet c (Or.inr hμ)
  have hm (B : Set (Z × A)) (hB : MeasurableSet B) (z : Z) :
      MemLp (fun x ↦ g B (z,x)) 2 μ := by
    convert hc.indicator (measurable_prodMk_left (x := z) hB).nullMeasurableSet using 1
    ext x
    by_cases hx : x ∈ s <;> simp [g,hx,indicator,mem_preimage]
    rfl
  have zero : Realized μ (g ∅) := by
    refine ⟨fun _ ↦ 0,stronglyMeasurable_const,fun _ ↦ ?_⟩
    simpa [g,indicator,Pi.zero_def] using (Lp.coeFn_zero ℝ 2 μ).symm
  have full : Realized μ (g univ) := by
    refine ⟨fun _ ↦ hc.toLp _,stronglyMeasurable_const,fun _ ↦ ?_⟩
    simpa [g] using hc.coeFn_toLp.symm
  change Realized μ (g E)
  induction E,hE using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      (MeasurableSpace.isPiSystem_measurableSet.prod MeasurableSpace.isPiSystem_measurableSet) with
  | empty => exact zero
  | basic B hB =>
    obtain ⟨R,hR,T,hT,rfl⟩ := hB
    have h := memLp_indicator_const 2 (hs.inter hT).nullMeasurableSet c
      (Or.inr (ne_top_of_le_ne_top hμ (measure_mono inter_subset_left)))
    refine ⟨R.indicator (fun _ ↦ h.toLp _), stronglyMeasurable_const.indicator hR, fun z ↦ ?_⟩
    by_cases hz : z ∈ R
    · rw [indicator_of_mem hz]
      refine EventuallyEq.trans ?_ h.coeFn_toLp.symm
      filter_upwards with x
      by_cases hx : x ∈ s <;> simp [g,hz,hx,indicator,mem_prod,mem_inter_iff]
      split_ifs <;> simp_all only [mem_prod,mem_inter_iff]; tauto
    · rw [indicator_of_notMem hz]
      simpa [g,hz,indicator,Pi.zero_def] using (Lp.coeFn_zero ℝ 2 μ).symm
  | compl B hB ih =>
    convert full.sub ih using 1
    ext p
    by_cases hx : p.2 ∈ s <;> by_cases hp : p ∈ B <;> simp [g,hx,hp]
  | iUnion f hd hf ih =>
    let U (n : ℕ) := ⋃ i < n, f i
    have hu (n : ℕ) : Realized μ (g (U n)) := by
      induction n with
      | zero => simpa [U] using zero
      | succ n hn =>
        have d : Disjoint (U n) (f n) :=
          disjoint_iUnion_left.mpr fun i => disjoint_iUnion_left.mpr fun h => hd (ne_of_lt h)
        convert hn.add (ih n) using 1
        ext p
        rw [show U (n + 1) = U n ∪ f n from Set.biUnion_lt_succ f n]
        by_cases hp : p.2 ∈ s <;> simp [g,hp,indicator_union_of_disjoint d]
    apply Realized.limit hu (hm _ (MeasurableSet.iUnion hf))
    · intro z
      refine ⟨_,hc.integrable_sq,fun n x ↦ ?_⟩
      by_cases hx : x ∈ s <;> by_cases hu : (z,x) ∈ U n <;>
        by_cases hf : (z,x) ∈ ⋃ i, f i <;> simp [g,hx,hu,hf,sq_nonneg]
    · intro p
      apply tendsto_const_nhds.congr'
      by_cases hp : p ∈ ⋃ i, f i
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hp
        filter_upwards [eventually_gt_atTop i] with n hn
        have hh : p ∈ U n := mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hn, hi⟩⟩
        by_cases hx : p.2 ∈ s <;> simp [g,hx,hp,hh]
      · filter_upwards with n
        have hh : p ∉ U n := by
          intro hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact hp (mem_iUnion.mpr ⟨i, (mem_iUnion.mp hi).choose_spec⟩)
        by_cases hx : p.2 ∈ s <;> simp [g,hx,hp,hh]

private theorem simple {s : Set A} (hs : MeasurableSet s) (hμ : μ s ≠ ∞)
    (q : SimpleFunc (Z × A) ℝ) :
    Realized μ (fun p : Z × A ↦ s.indicator (fun x ↦ q (p.1,x)) p.2) := by
  induction q using SimpleFunc.induction with
  | const c h =>
    simpa [SimpleFunc.piecewise, Set.piecewise, indicator] using rectangles hs hμ c _ h
  | @add f g _ hf hg =>
    convert hf.add hg using 1
    ext p
    by_cases hp : p.2 ∈ s <;> simp [hp]

theorem sections [SigmaFinite μ] (hm : Measurable V)
    (hv : ∀ z, MemLp (fun x ↦ V (z,x)) 2 μ) :
    StronglyMeasurable (fun z ↦ (hv z).toLp _) := by
  let q := SimpleFunc.approxOn _ hm univ 0 (mem_univ _)
  let U := fun n (p : Z × A) ↦ (spanningSets μ n).indicator (fun x ↦ q n (p.1,x)) p.2
  have h (n : ℕ) : Realized μ (U n) :=
    simple (measurableSet_spanningSets _ _) (measure_spanningSets_lt_top _ _).ne _
  have hb (z : Z) : ∃ b : A → ℝ, Integrable b μ ∧ ∀ n x, (U n (z,x) - V (z,x))^2 ≤ b x := by
    refine ⟨_,(hv z).integrable_sq.const_mul 9,fun n x ↦ ?_⟩
    have hn : |U n (z,x)| ≤ |V (z,x)| + |V (z,x)| := by
      by_cases hx : x ∈ spanningSets μ n
      · unfold U
        rw [indicator_of_mem hx]
        exact SimpleFunc.norm_approxOn_zero_le hm (mem_univ _) (z,x) n
      · simp [U,hx,abs_nonneg]
    have he := (abs_sub _ _).trans (add_le_add_left hn |V (z,x)|)
    have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hh
    exact hh.trans_eq (by nlinarith [sq_abs (V (z,x))])
  have hl (p : Z × A) : Tendsto (fun n ↦ U n p) atTop (𝓝 (V p)) := by
    refine (SimpleFunc.tendsto_approxOn hm (mem_univ 0) (subset_closure (mem_univ (V p)))).congr' ?_
    obtain ⟨k,hk⟩ := mem_iUnion.mp (show p.2 ∈ ⋃ n, spanningSets μ n by simp)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (indicator_of_mem (monotone_spanningSets μ hn hk) (fun x ↦ q n (p.1,x))).symm
  obtain ⟨X,hX,he⟩ := Realized.limit h hv hb hl
  convert hX using 1
  exact funext fun z ↦ Lp.ext ((hv z).coeFn_toLp.trans (he z))
end Unified.Parametric
