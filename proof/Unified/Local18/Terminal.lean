import Unified.Paths
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-!
Two distinct consequences of a fixed-time boundary hit. For the small-Z
bound it forces positive mass locally. For the large-Z bound it forces
a zero in the smaller profile, even when a positive difference survives.
This uses only the terminal order in an ordered coupling.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

/-- A fixed-time reading, in the notation of TerminalRead and NormalizedHit
(24c8b2aa). The measurable detector itself is supplied by the caller. -/
def readsUnit (E : Set FM) (v : FM → ℝ → ℝ≥0) (ν : FM) : Prop :=
  Continuous (v ν) ∧ (ν : Measure ℝ) = Paths.densityMeasure (v ν) ∧
    (ν ∈ E ↔ (frontier {x | (v ν x : ℝ) = 0} ∩ Ioo ((0 : ℝ) - 1) (0 + 1)).Nonempty)

theorem continuous_density_order {f g : ℝ → ℝ≥0} (hf : Continuous f) (hg : Continuous g)
    (h : Paths.densityMeasure f ≤ Paths.densityMeasure g) :
    ∀ x, f x ≤ g x := by
  have ae : (fun x => (f x : ℝ≥0∞)) ≤ᵐ[volume] (fun x => (g x : ℝ≥0∞)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf.measurable.coe_nnreal_ennreal ?_
    intro s hs _
    rw [← withDensity_apply _ hs, ← withDensity_apply _ hs]
    exact h s
  have eq : (fun x => max (f x) (g x)) = g := by
    apply ((hf.max hg).ae_eq_iff_eq volume hg).mp
    filter_upwards [ae] with x hx using max_eq_right (ENNReal.coe_le_coe.mp hx)
  exact fun x => max_eq_right_iff.mp (congrFun eq x)

theorem ordered_zero {E : Set FM} {v : FM → ℝ → ℝ≥0} {μ ν : FM}
    (big : readsUnit E v μ) (small : readsUnit E v ν)
    (ord : (ν : Measure ℝ) ≤ (μ : Measure ℝ)) (hit : μ ∈ E) :
    ∃ z ∈ Icc (-1 : ℝ) 1, (v ν z : ℝ) = 0 := by
  obtain ⟨z, hz, hi⟩ := big.2.2.mp hit
  have h0 : (v μ z : ℝ) = 0 :=
    (isClosed_eq (NNReal.continuous_coe.comp big.1) continuous_const).frontier_subset hz
  rw [small.2.1, big.2.1] at ord
  have hle : (v ν z : ℝ) ≤ (v μ z : ℝ) :=
    continuous_density_order small.1 big.1 ord z
  simp only [zero_sub, zero_add] at hi
  exact ⟨z, Ioo_subset_Icc_self hi, le_antisymm (hle.trans_eq h0) (v ν z).coe_nonneg⟩

theorem positive_mass_of_hit {E : Set FM} {v : FM → ℝ → ℝ≥0} {μ : FM}
    (r : readsUnit E v μ) (hit : μ ∈ E) :
    0 < (μ : Measure ℝ) (Icc (-2) 2) := by
  obtain ⟨z, hz, hi⟩ := r.2.2.mp hit
  simp only [zero_sub, zero_add] at hi
  have ex : ∃ x ∈ Ioo (-1 : ℝ) 1, (v μ x : ℝ) ≠ 0 := by
    by_contra! no
    exact hz.2 (mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (isOpen_Ioo.mem_nhds hi) fun x hx => no x hx))
  let U := {x | (v μ x : ℝ) ≠ 0} ∩ Ioo (-1 : ℝ) 1
  have op : IsOpen U :=
    (isClosed_eq (NNReal.continuous_coe.comp r.1) continuous_const).isOpen_compl.inter isOpen_Ioo
  obtain ⟨x,hx,hp⟩ := ex
  have pu := op.measure_pos volume ⟨x,hp,hx⟩
  rw [r.2.1, Paths.densityMeasure]
  apply pos_of_ne_zero
  rw [ne_eq, withDensity_apply_eq_zero r.1.measurable.coe_nnreal_ennreal]
  refine ne_of_gt (pu.trans_le (measure_mono ?_))
  rintro y ⟨hy, yl, yu⟩
  exact ⟨fun h => hy (by simp [ENNReal.coe_eq_zero.mp h]), by linarith, by linarith⟩

/-- Transfer a terminal bridge bound to the recovered continuous density.
Both readings are densities of X almost surely, not necessarily equal at
every prescribed point. The resulting exceptional set of spatial points
may depend on the law, which is enough for the spatial integral. -/
theorem transfer_descent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → FM} {v : FM → ℝ → ℝ≥0} {G : Ω → ℝ → ℝ≥0}
    {W F : ℝ → ℝ} (mx : Measurable X)
    (mv : Measurable (fun p : FM × ℝ => (v p.1 p.2 : ℝ)))
    (mg : Measurable (Function.uncurry G))
    (vr : ∀ᵐ η ∂P.map X, Continuous (v η) ∧ (η : Measure ℝ) = Paths.densityMeasure (v η))
    (gr : ∀ᵐ w ∂P, (X w : Measure ℝ) = Paths.densityMeasure (G w))
    (bridge : ∀ x, P.real {w | (G w x : ℝ) ≤ W x / 2} ≤ F x) :
    ∀ᵐ x ∂(volume : Measure ℝ), (P.map X).real {η | (v η x : ℝ) < W x / 2} ≤ F x := by
  have eq : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ w ∂P, (v (X w) x : ℝ) = (G w x : ℝ) := by
    refine (Measure.ae_ae_comm ?_).mp ?_
    · exact measurableSet_eq_fun (mv.comp ((mx.comp measurable_fst).prodMk measurable_snd))
        (NNReal.continuous_coe.measurable.comp mg)
    filter_upwards [ae_of_ae_map mx.aemeasurable vr, gr] with w vw gw
    have mw : Measurable (G w) := mg.comp (measurable_const.prodMk measurable_id)
    have e := (withDensity_eq_iff_of_sigmaFinite
      vw.1.measurable.coe_nnreal_ennreal.aemeasurable
      mw.coe_nnreal_ennreal.aemeasurable).mp (vw.2.symm.trans gw)
    filter_upwards [e] with x ex using congrArg (fun t : ℝ≥0 => (t : ℝ)) (ENNReal.coe_injective ex)
  filter_upwards [eq] with x hx
  have m : Measurable (fun η => (v η x : ℝ)) := mv.comp (measurable_id.prodMk measurable_const)
  rw [map_measureReal_apply mx (measurableSet_lt m measurable_const)]
  refine le_trans ?_ (bridge x)
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [hx] with w hw
  exact fun h => hw.symm.trans_le (le_of_lt h)

end Unified.Local18
