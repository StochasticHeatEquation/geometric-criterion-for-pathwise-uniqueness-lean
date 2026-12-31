import FarReach
open MeasureTheory Filter Set Group06.Disjoint
open scoped ENNReal NNReal
noncomputable section
namespace FarPair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h : ℝ}

open SheTheorem TopologicalSpace
variable [F.IsComplete P] [F.IsRightContinuous]
variable (e : Label P F q H a K C c h)

def StoppedWalsh (W : WhiteNoise P F) : Prop :=
  ∀ v ∈ Icc e.t 2, ∃ (g : ℝ≥0 → Ω → ℝ → ℝ) (hg : PredictableField F g),
    LocallySquareIntegrable P g ∧
    (∀ᵐ z ∂(volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)),
      z.1.toNNReal ∈ Ioc e.t v → z.2.2 ∉ e.J z.1.toNNReal → zeroExtendField g z = 0) ∧
    ∀ n : ℕ, 0 < n → ∃ J : ℝ≥0 → Ω → ℝ,
      (∀ᵐ z ∂P, Continuous (fun t => J t z)) ∧
      (∀ t, J t =ᵐ[P] (integralUpTo W (hg.stopField (hitTime hg v n))
        (hit_mem (P:=P) hg v n) t : Ω → ℝ)) ∧
      ∀ᵐ z ∂P, ∀ r ∈ Icc e.t v, r ≤ cut (pathEnergy g) v n z →
        e.X v r z = e.X v e.t z + (J r z - J e.t z)

theorem walsh_of_stops {W : WhiteNoise P F} (hw : StoppedWalsh e W) :
    Walsh e W := by
  intro v hv
  obtain ⟨g,hg,hl,hs,he⟩ := hw v hv
  refine ⟨g,hg,hl,hs,?_⟩
  let I := localIntegral W hg hl
  have hall (n : ℕ) : ∀ᵐ z ∂P, 0 < n → cut (pathEnergy g) v n z = v →
      ∀ r ∈ Icc e.t v, e.X v r z = e.X v e.t z + (I r z - I e.t z) := by
    by_cases hn : 0 < n
    · obtain ⟨J,hj,heq,hb⟩ := he n hn
      have eq (t : ℝ≥0) : stoppedProcess I (τ g v n) t =ᵐ[P] J t :=
        (stopped_localIntegral_ae W hg hl (hitTime hg v n) (hit_mem hg v n) t).trans (heq t).symm
      have hc := continuous_stopped_path (τ g v n) (localIntegral_spec W hg hl).1.1
      filter_upwards [ae_all_iff.mpr (fun i => eq (denseSeq ℝ≥0 i)),hj,hb] with z eqz hcz hzb
      have same : ∀ t, stoppedProcess I (τ g v n) t z = J t z :=
        fun t => congrFun ((denseRange_denseSeq ℝ≥0).equalizer (hc z) hcz (funext eqz)) t
      intro _ hvz r hr
      rw [hzb r hr (hr.2.trans_eq hvz.symm), ← same r, ← same e.t]
      simp only [stoppedProcess,τ,hvz,min_eq_left (WithTop.coe_le_coe.mpr hr.2),
        min_eq_left (WithTop.coe_le_coe.mpr hv.1)]
      rfl
    · exact .of_forall fun z h => (hn h).elim
  filter_upwards [ae_all_iff.mpr hall,hl v] with z hh hf
  obtain ⟨n,hn,heq⟩ := cut_reaches (pathEnergy_mono g z) (lt_top_iff_ne_top.mpr hf)
  exact hh n hn heq

#print axioms walsh_of_stops
end FarPair
