import Unified.Theory09.Marks

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {g f : Ω × Point → ℝ}

/-- A single integrable bound for every time and all truncation levels. -/
theorem integrable_budget (D : MarkedPRM a P F) (h : MarkedPredictable F g)
    (hi : Integrable g (P.prod (intensity a))) :
    ∃ B : Ω → ℝ, Integrable B P ∧ ∀ n, ∀ᵐ ω ∂P, ∀ t,
      |D.value (trunc (exhaustion a) Nat.cast g n) t ω| ≤ B ω := by
  let u := trunc (exhaustion a) Nat.cast g
  let b := fun n ω => ENNReal.ofReal (D.rawBudget (u n) ω)
  have hu : Approx a F g u := canonical h a
  have hm (n : ℕ) : AEMeasurable (b n) P := by
    obtain ⟨A,hA⟩ := (hu.finite n).support
    obtain ⟨B,hB⟩ := (hu.finite n).bounded
    exact (D.raw_budget A (hu.finite n).pred hB hA).1.aemeasurable.ennreal_ofReal
  have hmono : ∀ᵐ ω ∂P, Monotone (fun n => b n ω) := by
    have he (n : ℕ) := budget_mono D (hu.finite n) (hu.finite (n+1))
      (fun z => trunc_mono a g z (Nat.le_succ n))
    filter_upwards [ae_all_iff.mpr he] with ω hw
    exact monotone_nat_of_le_succ fun n => ENNReal.ofReal_le_ofReal (hw n)
  have hb : (∫⁻ ω, ⨆ n, b n ω ∂P) < ∞ := by
    rw [lintegral_iSup' hm hmono]
    refine lt_of_le_of_lt (b := 2 * ∫⁻ z, ‖g z‖ₑ ∂P.prod (intensity a)) (iSup_le ?_)
      (ENNReal.mul_lt_top (by norm_num) hi.hasFiniteIntegral)
    intro n
    obtain ⟨A,hA⟩ := (hu.finite n).support
    obtain ⟨B,hB⟩ := (hu.finite n).bounded
    unfold b
    rw [D.raw_budget_lintegral A (hu.finite n).pred hB hA]
    apply mul_le_mul_right
    apply lintegral_mono
    intro z
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hu.dom n z)
  have hM : AEMeasurable (fun ω => ⨆ n, b n ω) P := AEMeasurable.iSup hm
  refine ⟨_,integrable_toReal_of_lintegral_ne_top hM hb.ne,fun n => ?_⟩
  obtain ⟨A,hA⟩ := (hu.finite n).support
  obtain ⟨B,hB⟩ := (hu.finite n).bounded
  filter_upwards [D.raw_abs_le A (hu.finite n).pred hB hA,ae_lt_top' hM hb.ne] with ω hw ht
  intro t
  refine (hw t).trans ?_
  have he := ENNReal.toReal_mono ht.ne (le_iSup (fun i => b i ω) n)
  unfold b at he
  rwa [ENNReal.toReal_ofReal (D.rawBudget_nonneg _ _)] at he

theorem localOne_of_integrable (hi : Integrable g (P.prod (intensity a))) :
    LocalOne a P g := by
  intro t
  filter_upwards [hi.prod_right_ae] with ω hw
  exact (hw.integrableOn (s := {q : Point | q.1 ≤ t})).hasFiniteIntegral

theorem value_centered (D : MarkedPRM a P F) (h : MarkedPredictable F g)
    (hi : Integrable g (P.prod (intensity a))) (t : ℝ≥0) :
    Integrable (D.value g t) P ∧ (∫ ω, D.value g t ω ∂P) = 0 := by
  let u := trunc (exhaustion a) Nat.cast g
  have hu : Approx a F g u := canonical h a
  obtain ⟨B,hB,hb⟩ := integrable_budget D h hi
  have hv (n : ℕ) := window_mean D (hu.finite n) t
  have hm (n : ℕ) := (hv n).1.aestronglyMeasurable
  have hd (n : ℕ) : ∀ᵐ ω ∂P, ‖D.value (u n) t ω‖ ≤ B ω :=
    (hb n).mono fun ω hw => (Real.norm_eq_abs _).le.trans (hw t)
  have ht : ∀ᵐ ω ∂P, Tendsto (fun n => D.value (u n) t ω) atTop (𝓝 (D.value g t ω)) := by
    have hl := localOne_of_integrable hi
    filter_upwards [D.integrable_N h hl t,hl.integrable h t] with ω hN hv'
    exact (hu.section_limit hN).sub (hu.section_limit hv')
  constructor
  · refine hB.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht) ?_
    filter_upwards [ae_all_iff.mpr hd,ht] with ω hw hw'
    exact le_of_tendsto hw'.norm (.of_forall hw)
  · have H := tendsto_integral_of_dominated_convergence B hm hB hd ht
    exact tendsto_nhds_unique H (tendsto_const_nhds.congr' (.of_forall fun n => (hv n).2.symm))


/-- The split is arbitrary. Its two pieces need only L² and L¹, respectively.
The integral on the left is defined by the original ucp convention. -/
theorem compensated_mean [F.IsComplete P] (D : MarkedPRM a P F)
    (hf : MarkedPredictable F f) (hg : MarkedPredictable F g)
    (hf2 : MemLp f 2 (P.prod (intensity a))) (hg1 : Integrable g (P.prod (intensity a)))
    {I : ℝ≥0 → Ω → ℝ} (hi : IsIntegral D (fun ω p => f (ω,p) + g (ω,p)) I)
    (t : ℝ≥0) : Integrable (I t) P ∧ (∫ ω, I t ω ∂P) = 0 := by
  let L : Localization a P F f :=
    ⟨fun n _ => (n : ℝ≥0),fun n => isStoppingTime_const F (n:ℝ≥0),
      fun n => stopped_memLp (isStoppingTime_const F (n:ℝ≥0)) hf2,
      fun r => .of_forall fun _ => by
        obtain ⟨n,hn⟩ := exists_nat_ge r
        exact ⟨n, WithTop.coe_le_coe.mpr hn⟩⟩
  have hl := localOne_of_integrable hg1
  have h₁ := D.integral_spec L.cost_finite hf
  have h₂ := (D.canonical_iff g _).mp (D.converges_one hg hl)
  have he := hi.unique (Stable.IsIntegral.add (g := f) (f := g) h₁ h₂ L.cost_finite hl.localCost hf hg)
  have ht := (h₁.localized_eq hf L t).trans (D.localized_of_square hf L hf2 t)
  have hx : I t =ᵐ[P] D.process hf hf2 t + D.value g t := by
    filter_upwards [he,ht] with ω hw hk
    exact (hw t).trans (congrArg (fun x => x + D.value g t ω) hk)
  have hJ := (D.process_martingale hf hf2).integrable t
  obtain ⟨hV,hE⟩ := value_centered D hg hg1 t
  refine ⟨(hJ.add hV).congr hx.symm,?_⟩
  rw [integral_congr_ae hx]
  simp only [Pi.add_apply]
  rw [integral_add hJ hV,process_centered,hE,add_zero]

end Unified.Theory09
