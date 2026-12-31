import Unified.Theory11.StoppedAtomicProof14
import Unified.Theory11.AtomicRepresentative14

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Tail
open SHEG14.Selected SHEG14.Noise SHEClosed.Actual.Limit SHEUnified.G20Desc Unified.Theory14.Source
open scoped NNReal ENNReal Topology RealInnerProductSpace
namespace SHEG14.StoppedSquare
variable {Ω E U ι : Type*} [m : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {P : Measure Ω} {R : Measure U} {ρ : U → Ω} {F : Filtration ℝ≥0 m}
    {F' : Filtration ℝ≥0 mU}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Countable ι] [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    [F.IsRightContinuous] [F'.IsComplete R] [F'.IsRightContinuous]
    {b : HilbertBasis ι ℝ E} {H : ℝ≥0 → Ω → ℝ → E}
    {a : Index} {D : MarkedPRM a R F'} {M : ℝ≥0 → Ω → E} {J : ℝ≥0 → U → E}
    {G : Set Ω} {r T : ℝ≥0} {n : ℕ} {N : Ω → Measure Point}

theorem exact_atomic_second (hn : 0 < n) (a : Index) :
    (∫⁻ z, ‖weight (atomic a hn) z‖ₑ ^ (2:ℕ) ∂marks a) = 2 := by
  have hν : marks a (Ioi (threshold a n)) = 2 * (n:ℝ≥0∞)^2 := by
    rw [threshold_mass a hn, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  simpa only [weight,atomic,one_div] using mark_square a hn measurableSet_Ioi hν

theorem stop_meas (p : Pred F H) (ha : Adapted F M)
    (hc : ∀ ω, IsCadlag (fun t => M t ω)) (l : ℝ) :
    Measurable (stopY H M r T l) ∧ Measurable (stopZ H M r T l) := by
  let A := energy (window r T H)
  let τ := hit A T (ENNReal.ofReal (l^2))
  have hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) :=
    hit_stop (norm_energy_adapted (window_pred p)) (detect_mono (energy_mono _)) T _
  have hJ := stopped_adapted (increment_adapted ha r) (increment_cadlag hc r) hτ
  change Adapted F (stopJ H M r T l) at hJ
  have hcJ (ω : Ω) : IsCadlag (fun t => stopJ H M r T l t ω) :=
    cadlag_min (increment_cadlag hc r ω) (τ ω)
  exact ⟨peak_meas_cadlag hJ hcJ T,((hJ T).mono (F.le T) le_rfl).eNorm⟩

theorem stopJ_ae (e : ∀ᵐ z ∂R, ∀ t, J t z = M t (ρ z)) (l : ℝ) :
    ∀ᵐ z ∂R, ∀ t, stopJ (up ρ H) J r T l t z = stopJ H M r T l t (ρ z) := by
  filter_upwards [e] with z hz t
  unfold stopJ increment
  have hcut : hit (energy (window r T (up ρ H))) T (ENNReal.ofReal (l^2)) z =
      hit (energy (window r T H)) T (ENNReal.ofReal (l^2)) (ρ z) := rfl
  rw [hcut,hz,hz]

theorem stopY_ae (e : ∀ᵐ z ∂R, ∀ t, J t z = M t (ρ z)) (l : ℝ) :
    stopY (up ρ H) J r T l =ᵐ[R] fun z => stopY H M r T l (ρ z) := by
  filter_upwards [stopJ_ae (H:=H) (r:=r) (T:=T) e l] with z hz
  simp only [stopY,peak,size,hz]

theorem stopZ_ae (e : ∀ᵐ z ∂R, ∀ t, J t z = M t (ρ z)) (l : ℝ) :
    stopZ (up ρ H) J r T l =ᵐ[R] fun z => stopZ H M r T l (ρ z) := by
  filter_upwards [stopJ_ae (H:=H) (r:=r) (T:=T) e l] with z hz
  simp only [stopZ,hz]

/-- Explicit stopped witnesses project back through the same physical mark
read. Their integrals transfer exactly, not just one-sided inequalities. -/
theorem project_stop {hn : 0 < n} (d : Projection R P ρ)
    (couple : (fun z => N (ρ z)) =ᵐ[R] noise D hn)
    (base : ∀ t, Measurable[F' t, F t] ρ)
    (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞)
    (u : HilbertRead n P N b H T M) (ha : Adapted F M)
    (hc : ∀ ω, IsCadlag (fun t => M t ω))
    (hG : MeasurableSet[F r] G) (l : ℝ) (hl : 0 < l) :
    StopData (P.restrict G) (maximum r T M) (clock 2 r T H)
      (stopY H M r T l) (stopZ H M r T l) l := by
  have p' := up_pred base p
  obtain ⟨J,j,_,_,he⟩ := (construct b D hn p' (up_finite d hf)).2
  have e := he _ (extend_read d couple u)
  change ∀ᵐ z ∂R, ∀ t, J t z = M t (ρ z) at e
  have hsel := atomic_stopped_data j p' (clock_window_finite (up_finite d hf) r)
    (weight_meas (atomic a hn)) (exact_atomic_second hn a) (base r hG) l hl
  have hY := stopY_ae (H:=H) (r:=r) (T:=T) e l
  have hZ := stopZ_ae (H:=H) (r:=r) (T:=T) e l
  have hX := maximum_ae e r T
  have hm := stop_meas (r:=r) (T:=T) p ha hc l
  have hGm := F.le r _ hG
  have hG' := d.measurable hGm
  rcases hsel with ⟨_,hselEq,hselDoob,hselIso⟩
  have ey : (∫⁻ z in ρ ⁻¹' G, stopY (up ρ H) J r T l z ^ (2:ℕ) ∂R) =
      ∫⁻ ω in G, stopY H M r T l ω ^ (2:ℕ) ∂P := by
    refine (lintegral_congr_ae ((ae_restrict_of_ae hY).mono (fun z hz => ?_))).trans
      (d.mean hGm (hm.1.pow_const 2))
    exact congrArg (fun x : ℝ≥0∞ => x ^ (2:ℕ)) hz
  have ez : (∫⁻ z in ρ ⁻¹' G, stopZ (up ρ H) J r T l z ^ (2:ℕ) ∂R) =
      ∫⁻ ω in G, stopZ H M r T l ω ^ (2:ℕ) ∂P := by
    refine (lintegral_congr_ae ((ae_restrict_of_ae hZ).mono (fun z hz => ?_))).trans
      (d.mean hGm (hm.2.pow_const 2))
    exact congrArg (fun x : ℝ≥0∞ => x ^ (2:ℕ)) hz
  refine ⟨hm.1,?_,?_,?_⟩
  · apply (ae_restrict_iff' hGm).mpr
    apply (d.ae (B:=fun ω => ω ∈ G → clock 2 r T H ω < ENNReal.ofReal (l^2) →
      maximum r T M ω = stopY H M r T l ω)).mp
    have hgood : ∀ᵐ z ∂R, z ∈ ρ ⁻¹' G →
      clock 2 r T (up ρ H) z < ENNReal.ofReal (l^2) →
      maximum r T J z = stopY (up ρ H) J r T l z :=
        (ae_restrict_iff' hG').mp hselEq
    filter_upwards [hgood,hX,hY] with z hz hx hy hg hk
    exact hx.symm.trans ((hz hg hk).trans hy)
  · rw [ey,ez] at hselDoob
    exact hselDoob
  · rw [ez] at hselIso
    change _ = 2 * ∫⁻ z in ρ ⁻¹' G, min (clock 2 r T H (ρ z)) (ENNReal.ofReal (l^2)) ∂R at hselIso
    rw [d.mean hGm ((p.clock 2 r T).min measurable_const)] at hselIso
    exact hselIso

end SHEG14.StoppedSquare
#print axioms SHEG14.StoppedSquare.exact_atomic_second
#print axioms SHEG14.StoppedSquare.stop_meas
#print axioms SHEG14.StoppedSquare.project_stop
