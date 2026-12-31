import Unified.Theory09.MovingJump

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

open Laplace Clock
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}


theorem cap_exhausts (S : LocalSolution D γ μ X u) (hf : Gaussian.IsTest f)
    (T : ℝ≥0) (L : ℕ) :
    let v := fun z : Ω × Point => markField γ u f z.1 z.2
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, doubleStop a v X T L n ω = massStop (fun t => X t ω) T L := by
  intro v
  obtain ⟨_,_,hi,_⟩ := S.equation _ hf
  filter_upwards [hi.localCost T] with ω hw
  obtain ⟨k,hk⟩ := exists_nat_gt T
  obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt hw.ne
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop j] with n hn hn'
  exact min_eq_left ((massStop_le _ _ _).trans (costStop_ge
    (hk.le.trans (Nat.cast_le.mpr hn)) (hj.le.trans (Nat.cast_le.mpr hn'))))

omit [IsProbabilityMeasure P] in
theorem increasing_stop {τ : ℕ → Ω → ℝ≥0} {A : Ω → ℝ≥0 → ℝ≥0∞}
    (hm : ∀ n, AEMeasurable (fun ω => A ω (τ n ω)) P)
    (ht : ∀ ω, Monotone (fun n => τ n ω))
    (ha : ∀ ω, Monotone (A ω)) (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, τ n ω = θ ω) :
    AEMeasurable (fun ω => A ω (θ ω)) P ∧
    (∫⁻ ω, A ω (θ ω) ∂P) = ⨆ n, ∫⁻ ω, A ω (τ n ω) ∂P := by
  have hmono (ω) := (ha ω).comp (ht ω)
  have hi : (fun ω => ⨆ n, A ω (τ n ω)) =ᵐ[P] fun ω => A ω (θ ω) := by
    filter_upwards [he] with ω hw
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hmono ω))
      (tendsto_const_nhds.congr' (hw.mono fun n h => congrArg (A ω) h.symm))
  exact ⟨(AEMeasurable.iSup hm).congr hi,
    (lintegral_congr_ae hi.symm).trans (lintegral_iSup' hm (ae_of_all _ hmono))⟩

def jumpMass (D : MarkedPRM a P F) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (γ : ℝ) (f : ℝ → ℝ) (ω : Ω) (s : ℝ≥0) :=
  ∫⁻ p in before s, ENNReal.ofReal (expAtom X u γ f ω p) ∂D.N ω

variable [F.IsComplete P] [F.IsRightContinuous]

theorem jumpMass_real (S : LocalSolution D γ μ X u) (hf : Gaussian.IsTest f)
    (hn : ∀ x, 0 ≤ f x) (θ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P, 0 ≤ markBill D.N θ (expAtom X u γ f) ω ∧
      jumpMass D X u γ f ω (θ ω) = ENNReal.ofReal (markBill D.N θ (expAtom X u γ f) ω) := by
  filter_upwards [projection_exp_jump S hf,D.unit_atoms,exp_removal S hf hn]
    with ω hw hu hi
  let ν := (D.N ω).restrict (before (θ ω))
  have he : expAtom X u γ f ω =ᵐ[ν] expPaid X u γ f ω := by
    filter_upwards [ae_restrict_of_ae hu] with p hp
    exact hw p (one_pos.trans_le hp).ne'
  have hI : Integrable (expPaid X u γ f ω) ν := (hi _ (D.N ω) (by simp)).1
  have hpos : 0 ≤ᵐ[ν] expAtom X u γ f ω := by
    filter_upwards [he] with p h
    rw [h]
    exact mul_nonneg (Real.exp_pos _).le (psi_nonneg _)
  exact ⟨integral_nonneg_of_ae hpos,
    (ofReal_integral_eq_lintegral_ofReal (hI.congr he.symm) hpos).symm⟩

theorem mass_stop_compensation (S : LocalSolution D γ μ X u) (T : ℝ≥0) (L R : ℕ) :
    let σ := fun ω => massStop (fun t => X t ω) T L
    let J := jumpMass D X u γ (test R)
    let B := fun ω => noiseDrift (stableRate a) γ (fun s => X s ω) u ω R
    AEMeasurable (fun ω => J ω (σ ω)) P ∧ AEMeasurable (fun ω => B ω (σ ω)) P ∧
    (∀ᵐ ω ∂P, J ω (σ ω) < ∞ ∧ B ω (σ ω) < ∞) ∧
    (∫⁻ ω, J ω (σ ω) ∂P) = ∫⁻ ω, B ω (σ ω) ∂P := by
  intro σ J B
  let v := fun z : Ω × Point => markField γ u (test R) z.1 z.2
  let τ := doubleStop a v X T L
  have hf : Gaussian.IsTest (test R) := test_smooth R
  have hτ (ω : Ω) : Monotone (fun n => τ n ω) :=
    fun _ _ h => min_le_min le_rfl (costStop_mono a v ω h)
  have he := cap_exhausts S hf T L
  have hJ (ω : Ω) : Monotone (J ω) :=
    fun _ _ h => lintegral_mono_set (fun _ hp => le_trans hp h)
  have hB (ω : Ω) : Monotone (B ω) := by
    intro s t h
    apply lintegral_mono' _ le_rfl
    exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right
      (NNReal.coe_le_coe.mpr h)) le_rfl) le_rfl
  have h (n) : AEMeasurable (fun ω => J ω (τ n ω)) P ∧
      AEMeasurable (fun ω => B ω (τ n ω)) P ∧
      (∫⁻ ω, J ω (τ n ω) ∂P) = ∫⁻ ω, B ω (τ n ω) ∂P := by
    obtain ⟨hb,hj,hi,hm⟩ := exp_stopped_mean S T L R n
    have hr := jumpMass_real S hf (test_nonneg R) (τ n)
    have ej : (fun ω => J ω (τ n ω)) =ᵐ[P] fun ω =>
        ENNReal.ofReal (markBill D.N (τ n) (expAtom X u γ (test R)) ω) := hr.mono fun _ h => h.2
    have eb : (fun ω => B ω (τ n ω)) =ᵐ[P] fun ω => ENNReal.ofReal (B ω (τ n ω)).toReal :=
      hb.mono fun _ h => (ENNReal.ofReal_toReal h.ne).symm
    refine ⟨hj.aemeasurable.ennreal_ofReal.congr ej.symm,hi.aemeasurable.ennreal_ofReal.congr eb.symm,?_⟩
    exact (lintegral_congr_ae ej).trans (((ofReal_integral_eq_lintegral_ofReal hj
      (hr.mono fun _ h => h.1)).symm).trans ((congrArg ENNReal.ofReal hm).trans
      ((ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => ENNReal.toReal_nonneg)).trans
        (lintegral_congr_ae eb.symm))))
  obtain ⟨hj,ej⟩ := increasing_stop (A := J) (τ := τ) (fun n => (h n).1) hτ hJ he
  obtain ⟨hb,eb⟩ := increasing_stop (A := B) (τ := τ) (fun n => (h n).2.1) hτ hB he
  refine ⟨hj,hb,?_,ej.trans ((iSup_congr fun n => (h n).2.2).trans eb.symm)⟩
  filter_upwards [jumpMass_real S hf (test_nonneg R) σ,exp_noise S R] with ω hw hn
  exact ⟨hw.2.trans_lt ENNReal.ofReal_lt_top,(hn _).trans_lt ENNReal.ofReal_lt_top⟩

end Unified.Theory09
