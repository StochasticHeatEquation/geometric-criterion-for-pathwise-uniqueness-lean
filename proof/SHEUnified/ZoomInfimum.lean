import Unified.Local17.PositiveBoxes
import Unified.Local18.BoxLower

/-! Pass from a common tolerance in Physical.zoomAccess to the infimum
over the physical box, allowing a separate tolerance for each test. -/
open MeasureTheory ProbabilityTheory Set Unified
open scoped NNReal ENNReal

namespace SHEUnified.ZoomAccess

theorem finiteTestInfimum {K : Local17.Physical.Law} [∀ t, IsMarkovKernel (K t)]
    {k b L : ℝ} (access : Local17.Physical.zoomAccess K k b)
    (hL : 0 < L) (ne : (Local18.box L).Nonempty)
    (π : Local17.Physical.FM) (hπ : π ≠ 0)
    {m : ℕ} (g : Fin m → ℝ → ℝ) (hg : ∀ i, Gaussian.IsTest (g i))
    (ε : ℝ) (he : 0 < ε) (δ : Fin m → ℝ) (hd : ∀ i, 0 < δ i) :
    0 < ⨅ μ : ↥(Local18.box L),
      ((K (1-b).toNNReal μ.val).map (Local17.Physical.focus b k 0)).real
        {η | |Local18.moment η 128 - Local18.moment π 128| < ε ∧
          ∀ i, |Gaussian.pair η (g i) - Gaussian.pair π (g i)| < δ i} := by
  have small (s : Finset (Fin m)) :
      ∃ a : ℝ, 0 < a ∧ a ≤ ε ∧ ∀ i ∈ s, a ≤ δ i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨ε, he, le_rfl, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨a, ha, ae, hs⟩ := ih
      refine ⟨min a (δ i), lt_min ha (hd i), (min_le_left _ _).trans ae, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs j hj)
  obtain ⟨a, ha, ae, hs⟩ := small Finset.univ
  obtain ⟨μ₀, h₀⟩ := ne
  have : Nonempty ↥(Local18.box L) := ⟨⟨μ₀, h₀⟩⟩
  obtain ⟨p, hp, bound⟩ := access L hL
    ⟨⟨μ₀, Local18.hitBox_nonzero hL h₀⟩, h₀.2, h₀.1⟩ ⟨π, hπ⟩ m g
    (fun i => (hg i).1) (fun i => (hg i).2) a ha
  refine hp.trans_le (le_ciInf fun μ => ?_)
  let f := Local17.Physical.focus b k 0
  let P := K (1-b).toNNReal μ.val
  let O : Set Local17.Physical.FM :=
    {η | |Local18.moment η 128 - Local18.moment π 128| < ε ∧
      ∀ i, |Gaussian.pair η (g i) - Gaussian.pair π (g i)| < δ i}
  have mf : Measurable f := Local17.Physical.focus_meas _ _ _
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  have low : ENNReal.ofReal p ≤ (P.map f) O := by
    have u := bound ⟨μ.val, Local18.hitBox_nonzero hL μ.property⟩
      ⟨μ.property.2, μ.property.1⟩
    refine u.trans (le_trans (measure_mono ?_) (Measure.le_map_apply mf.aemeasurable _))
    intro η hη
    exact ⟨lt_of_lt_of_le hη.1 ae, fun i =>
      lt_of_lt_of_le (hη.2 i) (hs i (Finset.mem_univ i))⟩
  exact (ENNReal.toReal_ofReal hp.le).symm.le.trans
    (ENNReal.toReal_mono (measure_ne_top (P.map f) _) low)

theorem reachOfAccess {K : Local17.Physical.Law} [∀ t, IsMarkovKernel (K t)] {k : ℝ}
    (access : ∀ b ∈ Local18.delays, Local17.Physical.zoomAccess K k b) :
    Local18.targetReach K (fun b => Local17.Physical.focus b k 0) := by
  intro b hb L hL M δ hM hδ
  let f := Local17.Physical.focus b k 0
  let P := fun μ => (K (1-b).toNNReal μ).map f
  have prob (μ) : IsProbabilityMeasure (P μ) :=
    (Measure.isProbabilityMeasure_map_iff
      (Local17.Physical.focus_meas b k 0).aemeasurable).mpr inferInstance
  refine Local18.target_access (P := P) hM hδ (fun μ _ => prob μ) ?_
  intro ne π hπ g hg e he
  let A : Set Local17.Physical.FM :=
    {η | |Local18.moment η 128 - Local18.moment π 128| < e ∧
      ∀ _ : Fin 1, |Gaussian.pair η g - Gaussian.pair π g| < e}
  let q := fun μ : ↥(Local18.box L) => (P μ.val).real A
  have pos : 0 < ⨅ μ, q μ :=
    finiteTestInfimum (access b hb) hL ne π hπ (fun _ : Fin 1 => g)
      (fun _ => hg) e he (fun _ => e) (fun _ => he)
  have below : BddBelow (range q) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨μ, rfl⟩
    exact measureReal_nonneg
  refine ⟨⨅ μ, q μ, pos, ?_⟩
  intro μ hμ
  have := prob μ
  have sub : A ⊆ Local18.nearTest π g e := fun _ h => ⟨h.2 0, h.1⟩
  exact (ciInf_le below (⟨μ, hμ⟩ : ↥(Local18.box L))).trans
    (measureReal_mono (μ := P μ) sub)

end SHEUnified.ZoomAccess
