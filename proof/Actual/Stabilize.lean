import Actual.StrictPast
open MeasureTheory SheTheorem Filter Set Unified Unified.Absorption
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Driven
variable {p : Scheme} {h u v : Profile} {t r : ℝ}
open Stable ProbabilityTheory
variable {M M' : Tape} {μ : FiniteMeasure ℝ} {d : ℝ}

/-- Strict time order is sufficient. No simplicity or tie-breaking
assumption on a finite configuration is used. -/
theorem stabilize (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) (s : Finset Point)
    (hs : ∀ᵐ z ∂(M : Measure Point), z ∈ earlier t → z ∈ s) (ht : 0 < t) (x : ℝ) :
    (∀ᶠ n in atTop, iterate p μ d n M t x = field p μ d M t x) ∧
      field p μ d M t x = solve p (forcing p μ d M (field p μ d M)) t x := by
  classical
  induction s using Finset.strongInductionOn generalizing t x with
  | _ s ih =>
    have ha : ∀ᶠ n in atTop, ∀ z ∈ s, z ∈ earlier t →
        iterate p μ d n M z.1 z.2.1 = field p μ d M z.1 z.2.1 := by
      apply (eventually_all_finset s).mpr
      intro z hz
      by_cases hzt : z ∈ earlier t
      · have hu : s.filter (fun a => (a.1:ℝ) < z.1) ⊂ s :=
          Finset.filter_ssubset.mpr ⟨z,hz,lt_irrefl _⟩
        have hv : ∀ᵐ a ∂(M : Measure Point), a ∈ earlier (z.1:ℝ) →
            a ∈ s.filter (fun a => (a.1:ℝ) < z.1) := by
          filter_upwards [hs] with a h h'
          exact Finset.mem_filter.mpr ⟨h ⟨h'.1,h'.2.trans hzt.2⟩,h'.2⟩
        filter_upwards [(ih _ hu hv (NNReal.coe_pos.mpr hzt.1) z.2.1).1] with n hn _
        exact hn
      exact .of_forall fun _ h => (hzt h).elim
    have he : ∀ᶠ n in atTop, iterate p μ d n M t x =
        solve p (forcing p μ d M (field p μ d M)) t x := by
      obtain ⟨N,hN⟩ := eventually_atTop.1 ha
      filter_upwards [eventually_ge_atTop (N+1)] with n hn
      obtain _|n := n
      · omega
      apply solve_past p _ ht x
      intro r _ hr y
      exact force_past p μ d (M:=M) (M':=M) (t:=t) rfl
        (hs.mono fun z hz hz' => hN n (by omega) z (hz hz') hz') hr y
    have hm : field p μ d M t x = solve p (forcing p μ d M (field p μ d M)) t x :=
      (tendsto_const_nhds.congr' (he.mono (fun _ h => h.symm))).limsup_eq
    exact ⟨he.mono (fun _ h => h.trans hm.symm),hm⟩

theorem finite_solution (p : Scheme) (μ : FiniteMeasure ℝ) (hd : 0 < d)
    (hM : Sparse M) (ht : 0 < t) (x : ℝ) :
    0 ≤ field p μ d M t x ∧
    field p μ d M t x = forcing p μ d M (field p μ d M) t x -
      p.c * loss (fun r y => cutoff p.A p.n p.ξ p.γ y (field p μ d M r y)) t x := by
  have he (r : ℝ) (hr : 0 < r) (y : ℝ) :
      field p μ d M r y = solve p (forcing p μ d M (field p μ d M)) r y := by
    obtain ⟨s,hs⟩ := hM
    exact (stabilize p μ d s (hs.mono fun _ hz _ => hz) hr y).2
  have hm : Measurable (Function.uncurry (forcing p μ d M (field p μ d M))) :=
    (forcing_meas p μ d (field_meas p μ d)).comp (f:=fun z => (M,z))
      (measurable_const.prodMk measurable_id)
  rw [he t ht x]
  refine ⟨solve_nonneg p hm (forcing_excessive p μ hd hM _) ht x,?_⟩
  rw [driven_eq p hm ht x]
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  unfold smoothed
  simp_rw [he r hr.1]

end SHEClosed.Actual.Driven
