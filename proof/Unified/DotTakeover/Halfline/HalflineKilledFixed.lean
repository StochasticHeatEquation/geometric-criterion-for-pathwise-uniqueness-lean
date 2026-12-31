import Unified.DotTakeover.Halfline.HalflineActualDomination
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven
set_option maxHeartbeats 900000
attribute [local irreducible] killedIter killedField field
variable {H : Set ℝ} {d : ℝ} (p : Scheme) {β σ : FiniteMeasure ℝ}
    (side : H = Ioi d ∨ H = Iio d) (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H)
    (hle : β.toMeasure ≤ σ.toMeasure) (hu : p.A = univ)
    {M : Tape} (hs : Sparse M)
local notation "U" => killedIter H d p β
local notation "Y" => killedField H d p β M
local notation "Vfull" => field p σ 0 M
include side hb hle hu hs in
theorem actual_killed_fixed (q : Plane) :
    Y q.1 q.2 = markedSeed H d p β M Y q +
      ∫ z, gainProfile p Y z ∂kernel (weight H d p.C) q := by
  have hF := actual_full_killed_super p hu side hb hle hs
  have lim (q : Plane) := killed_field_limit p β side hb hs hF q
  have hm (j : ℕ) : Measurable (Function.uncurry (U j M)) :=
    (killed_iter_meas H d p β (open_side side).measurableSet j).comp
      (measurable_const.prodMk measurable_id)
  have mb : Measurable (Function.uncurry Y) :=
    (killed_field_meas H d p β (open_side side).measurableSet).comp
      (measurable_const.prodMk measurable_id)
  have bdd (z : Plane) := killed_field_bounded p β side hb hs hF z
  have bu (j : ℕ) (z : Plane) := killed_iter_bounded p β side hb hs hF j z
  have pointle (j : ℕ) (z : Plane) : U j M z.1 z.2 ≤ Y z.1 z.2 := by
    unfold killedField
    exact le_ciSup (f:=fun j => U j M z.1 z.2)
      ⟨Vfull z.1 z.2,forall_mem_range.mpr fun n => (bu n z).2⟩ j
  have gl (z : Plane) : Tendsto (fun j => gainProfile p (U j M) z) atTop (𝓝 (gainProfile p Y z)) := by
    have gap (j) : gainProfile p Y z - gainProfile p (U j M) z ∈
        Icc 0 (p.C * (Y z.1 z.2 - U j M z.1 z.2)) :=
      gain_increment univ z.2 p.radius p.shift p.power.1 p.power.2 p.drift (gain_bound p) (pointle j z)
    have hl : Tendsto (fun j => gainProfile p Y z - p.C * (Y z.1 z.2 - U j M z.1 z.2))
        atTop (𝓝 (gainProfile p Y z)) := by
      simpa using (tendsto_const_nhds (x:=gainProfile p Y z) (f:=atTop (α:=ℕ))).sub
        (((lim z).const_sub (Y z.1 z.2)).const_mul p.C)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun j => by linarith [(gap j).2]) (fun j => sub_nonneg.mp (gap j).1)
  have hi := tendsto_integral_of_dominated_convergence
    (μ:=kernel (weight H d p.C) q) (F:=fun j => gainProfile p (U j M)) (f:=gainProfile p Y)
    (gainProfile p Vfull) (fun j => (gainProfile_meas p (hm j)).aestronglyMeasurable) (hF.2.2.1 q)
    (fun j => ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (gainProfile_nonneg p z (bu j z).1)]
      exact gainProfile_mono p z (bu j z).2) (ae_of_all _ gl)
  let G := fun (u : Driven.Profile) (a : Point) => pulseCoeff H d p.C q a *
      (Ioi (0:ℝ≥0)).indicator (fun _ => strength p u a) a.1
  have strengthCont (a : Point) : Continuous (fun u : ℝ => cutoff p.A p.n p.ξ p.γ a.2.1 u) := by
    by_cases hy : a.2.1 ∈ Icc (-p.n) p.n ∩ p.A
    · simp only [cutoff,indicator_of_mem hy]
      exact ((Real.continuous_rpow_const p.power.1).comp
        (by fun_prop : Continuous (fun u : ℝ => min (max 0 u) p.n + p.ξ))).sub continuous_const
    simp only [cutoff,indicator_of_notMem hy]
    exact continuous_const
  have gL (a : Point) : Tendsto (fun j => G (U j M) a) atTop (𝓝 (G Y a)) := by
    by_cases ha : 0 < a.1
    · have ha' : a.1 ∈ Ioi (0:ℝ≥0) := ha
      simp only [G,indicator_of_mem ha',strength]
      have l := ((strengthCont a).tendsto (Y a.1 a.2.1)).comp (lim (a.1,a.2.1))
      exact (l.mul_const (max a.2.2 0)).const_mul (pulseCoeff H d p.C q a)
    · simp [G,ha]
  have gB (u : Driven.Profile) (a : Point) : ‖G u a‖ ≤ pulseCoeff H d p.C q a * (p.n^p.γ * max a.2.2 0) := by
    have hp := pulseCoeff_nonneg p side q a
    by_cases ha : 0 < a.1
    · have ha' : a.1 ∈ Ioi (0:ℝ≥0) := ha
      simp only [G,indicator_of_mem ha']
      rw [Real.norm_of_nonneg (mul_nonneg hp (strength_nonneg p u a))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((Joint.evolution p).bounds _ _).2 (le_max_right _ _)) hp
    · simp [G,ha]
      exact mul_nonneg hp (mul_nonneg (Real.rpow_nonneg p.radius _) (le_max_right _ _))
  have hsLimit := tendsto_integral_of_dominated_convergence (μ:=(M : Measure Point))
    (F:=fun j => G (U j M)) (f:=G Y)
    (fun a => pulseCoeff H d p.C q a * (p.n^p.γ * max a.2.2 0))
    (fun j => (sparse_integrable hs (G (U j M))).aestronglyMeasurable)
    (sparse_integrable hs _) (fun j => ae_of_all _ (gB (U j M))) (ae_of_all _ gL)
  have hseed : Tendsto (fun j => markedSeed H d p β M (U j M) q) atTop (𝓝 (markedSeed H d p β M Y q)) :=
    hsLimit.const_add _
  have hstep : Tendsto (fun j => U (j+1) M q.1 q.2) atTop (𝓝 (Y q.1 q.2)) :=
    (lim q).comp (tendsto_add_atTop_nat 1)
  have hstep' : Tendsto (fun j => markedSeed H d p β M (U j M) q +
      ∫ z, gainProfile p (U j M) z ∂kernel (weight H d p.C) q) atTop (𝓝 (Y q.1 q.2)) := by
    simpa only [killedIter,step,gainProfile,Function.uncurry] using hstep
  exact tendsto_nhds_unique hstep' (hseed.add hi)

#print axioms actual_killed_fixed
end SHEClosed.Actual.Takeover.Halfline
