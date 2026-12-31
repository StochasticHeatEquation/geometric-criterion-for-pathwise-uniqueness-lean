import FarWalshStops
open MeasureTheory Filter Set Group06.Disjoint
open scoped ENNReal NNReal
noncomputable section
namespace FarPair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h : ℝ}

open Unified.Stable SheTheorem
variable (e : Label P F q H a K C c h) [F.IsComplete P] [F.IsRightContinuous]
def OnStable {α : Index} (D : MarkedPRM α P F) : Prop :=
  ∀ v ∈ Icc e.t 2, ∃ (g : Ω → ℝ≥0 → ℝ → ℝ),
    Measurable[F.predictable.prod (borel ℝ)] (fun p : (ℝ≥0 × Ω) × ℝ => g p.1.2 p.1.1 p.2) ∧
    (∀ z t y, t ∉ Ioc e.t v → g z t y = 0) ∧
    (∀ᵐ z ∂P.prod (ds.prod (volume : Measure ℝ)),
      z.2.1 ∈ Ioc e.t v → z.2.2 ∉ e.J z.2.1 → g z.1 z.2.1 z.2.2 = 0) ∧
    (∀ᵐ z ∂P, clk α g v z < ∞) ∧
    ∀ n : ℕ, 0 < n → ∃ J : ℝ≥0 → Ω → ℝ,
      Unified.Stable.IsIntegral D (fun z p =>
        stopped (fun w => ↑(cut (clk α g) v n w)) (mark g) (z,p)) J ∧
      ∀ᵐ z ∂P, ∀ r ∈ Icc e.t v, r ≤ cut (clk α g) v n z →
        e.X v r z = e.X v e.t z + (J r z - J e.t z)

def OnWalsh (W : WhiteNoise P F) : Prop :=
  ∀ v ∈ Icc e.t 2, ∃ (g : ℝ≥0 → Ω → ℝ → ℝ) (hg : PredictableField F g),
    (∀ t z y, t ∉ Ioc e.t v → g t z y = 0) ∧ (∀ᵐ z ∂P, pathEnergy g v z < ∞) ∧
    (∀ᵐ z ∂(volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)),
      z.1.toNNReal ∈ Ioc e.t v → z.2.2 ∉ e.J z.1.toNNReal → zeroExtendField g z = 0) ∧
    ∀ n : ℕ, 0 < n → ∃ J : ℝ≥0 → Ω → ℝ,
      (∀ᵐ z ∂P, Continuous (fun t => J t z)) ∧
      (∀ t, J t =ᵐ[P] (integralUpTo W (hg.stopField (hitTime hg v n))
        (hit_mem (P:=P) hg v n) t : Ω → ℝ)) ∧
      ∀ᵐ z ∂P, ∀ r ∈ Icc e.t v, r ≤ cut (pathEnergy g) v n z →
        e.X v r z = e.X v e.t z + (J r z - J e.t z)


theorem stableFinite {α : Index} {D : MarkedPRM α P F} (hd : OnStable e D) : Stable e D := by
  apply stable_of_stops
  intro v hv
  obtain ⟨g,hp,h0,hs,hc,he⟩ := hd v hv
  refine ⟨g,hp,(fun z y => h0 z 0 y (fun h => (not_lt_of_ge zero_le) h.1)),hs,?_,he⟩
  intro T
  filter_upwards [hc] with z hz
  unfold clk at *
  have sub : Function.support (fun s => ∫⁻ y, ‖g z s y‖ₑ ^ α.val ∂volume) ⊆ Ioc 0 v := by
    intro s h
    by_contra h'
    have ho : s ∉ Ioc e.t v := fun h => h' ⟨lt_of_le_of_lt zero_le h.1,h.2⟩
    apply h
    simp [fun y => h0 z s y ho,ENNReal.zero_rpow_of_pos (show 0 < α.val by linarith [α.property.1])]
  rw [setLIntegral_eq_of_support_subset sub] at hz
  exact lt_of_le_of_lt (lintegral_mono_set (subset_univ _) |>.trans_eq (setLIntegral_univ _)) hz

theorem walshFinite {W : WhiteNoise P F} (hw : OnWalsh e W) : Walsh e W := by
  apply walsh_of_stops
  intro v hv
  obtain ⟨g,hp,h0,hc,hs,he⟩ := hw v hv
  refine ⟨g,hp,?_,hs,he⟩
  intro T
  filter_upwards [hc] with z hz
  unfold pathEnergy at *
  have sub : Function.support (spatialEnergy g z) ⊆ Ioc (0:ℝ) v := by
    intro s h
    by_contra h'
    have ho : s.toNNReal ∉ Ioc e.t v := by
      intro hh
      apply h'
      exact ⟨lt_of_not_ge (fun hl => hh.1.not_ge
        (Real.toNNReal_le_iff_le_coe.mpr (hl.trans e.t.property))),
        Real.toNNReal_le_iff_le_coe.mp hh.2⟩
    apply h
    simp [spatialEnergy, fun y => h0 s.toNNReal z y ho]
  rw [setLIntegral_eq_of_support_subset sub] at hz
  exact (lt_of_le_of_lt (lintegral_mono_set (subset_univ _) |>.trans_eq
    (setLIntegral_univ _)) hz).ne

#print axioms stableFinite
#print axioms walshFinite
end FarPair
