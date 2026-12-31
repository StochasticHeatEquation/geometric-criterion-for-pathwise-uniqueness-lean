import WhiteMass
import GrowthBridge
import Unified.Local16.MassBias
import Unified.Local16.RegularRoot

/-! Realize the mass likelihood up to time 2 only. The order input is also
restricted to [0,2]. No order beyond the original interval is used. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory SheTheorem Unified Unified.Couple
open scoped NNReal ENNReal
namespace SHEUnified.DC30
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {d ξ γ : ℝ}
    {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}

def size (X Y : Paths.Process Ω) (ω : Ω) (s : ℝ) :=
  Local16.massDifference X Y ω s.toNNReal

def ratioTwo (X Y : Paths.Process Ω) (d : ℝ) (s : ℝ≥0) (ω : Ω) :=
  Local16.ratio X Y d (min s 2) ω

def massLaw (P : Measure Ω) (X Y : Paths.Process Ω) (d : ℝ) :=
  P.withDensity (fun ω => ENNReal.ofReal (Local16.massDifference X Y ω 2 / d))

theorem law_eq (P : Measure Ω) (X Y : Paths.Process Ω) (d : ℝ) :
    massLaw P X Y d = Local16.Bias.law P (ratioTwo X Y d) 2 := by
  simp only [massLaw,Local16.Bias.law,ratioTwo,Local16.ratio,min_self]

theorem stop_two {M : ℝ≥0 → Ω → ℝ} (h : Martingale M F P) :
    Martingale (fun t => M (min t 2)) F P := by
  refine ⟨fun t => (h.1 _).mono (F.mono (min_le_left t 2)),?_⟩
  intro s t hst
  by_cases hs : s ≤ 2
  · simpa only [min_eq_left hs] using h.2 (le_min hst hs)
  · have h2 := le_of_not_ge hs
    simp only [min_eq_right h2,min_eq_right (h2.trans hst)]
    rw [condExp_of_stronglyMeasurable (F.le s) ((h.1 2).mono (F.mono h2)) (h.integrable 2)]

structure Likelihood (P : Measure Ω) (F : Filtration ℝ≥0 m) (X Y : Paths.Process Ω)
    (d : ℝ) : Prop where
  pos : 0 < d
  initial : ∀ᵐ ω ∂P, ratioTwo X Y d 0 ω = 1
  nn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ ratioTwo X Y d t ω
  mart : Martingale (ratioTwo X Y d) F P
  rc : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun s => ratioTwo X Y d s ω) (𝓝[>] t)
    (𝓝 (ratioTwo X Y d t ω))

theorem likelihood_of_mass {a : ℝ}
    (hx : Paths.PathData P F a μ X u) (hy : Paths.PathData P F a ν Y v)
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ (2:ℝ≥0), (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (mx : Martingale (fun t ω => ((X (min t 2) ω).mass : ℝ)) F P)
    (my : Martingale (fun t ω => ((Y (min t 2) ω).mass : ℝ)) F P) :
    Likelihood P F X Y d := by
  refine ⟨hd,?_,?_,?_,?_⟩
  · filter_upwards [hx.initial,hy.initial] with ω ha hb
    simp [ratioTwo,Local16.ratio,Local16.massDifference,ha,hb,he,hd.ne']
  · filter_upwards [ho] with ω h t
    apply div_nonneg _ hd.le
    apply sub_nonneg.mpr
    apply NNReal.coe_le_coe.mpr
    rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass]
    exact h _ (min_le_right t 2) univ
  · have eq : ratioTwo X Y d = d⁻¹ •
        (fun t ω => ((X (min t 2) ω).mass : ℝ) - (Y (min t 2) ω).mass) := by
      funext t ω
      simp only [ratioTwo,Local16.ratio,Local16.massDifference,Pi.smul_apply,
        smul_eq_mul,div_eq_inv_mul]
    rw [eq]
    exact (mx.sub my).smul _
  · have hm := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := ℝ))
    filter_upwards [hx.cadlag,hy.cadlag] with ω h k
    have hc : IsCadlag (fun t => Local16.ratio X Y d t ω) :=
      ((h.continuous_comp hm).sub (k.continuous_comp hm)).continuous_comp
        (continuous_id.div_const d)
    intro t
    by_cases ht : t < 2
    · unfold ratioTwo
      rw [min_eq_left ht.le]
      refine (hc.isRightContinuous t).congr' ?_
      filter_upwards [(gt_mem_nhds ht).filter_mono nhdsWithin_le_nhds] with s hs
      rw [min_eq_left hs.le]
    · have ht' := le_of_not_gt ht
      unfold ratioTwo
      rw [min_eq_right ht']
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [min_eq_right (ht'.trans (show t < s from hs).le)]

variable [F.IsRightContinuous] [F.IsComplete P]

theorem white_likelihood {W : WhiteNoise P F}
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hx : WhiteEquation W (shifted Set.univ ξ γ) μ X u)
    (hy : WhiteEquation W (shifted Set.univ ξ γ) ν Y v)
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ (2:ℝ≥0), (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) :
    Likelihood P F X Y d :=
  likelihood_of_mass hx.paths hy.paths hd he ho
    (Theory12.DC30.white_mass_two hξ hg hg' hx) (Theory12.DC30.white_mass_two hξ hg hg' hy)

theorem jump_likelihood {a : Stable.Index} {D : Stable.MarkedPRM a P F} {A : Set ℝ}
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hg : 1/a.val ≤ γ) (hg' : γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ (2:ℝ≥0), (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) :
    Likelihood P F X Y d := by
  have hγ := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hg
  have hi := (hA.measure_lt_top (μ := volume)).ne
  exact likelihood_of_mass hx.paths hy.paths hd he ho
    (stop_two (Local16.mass_martingale hA hx (Local16.regularized_root ha hi hξ hγ hg' hx)))
    (stop_two (Local16.mass_martingale hA hy (Local16.regularized_root ha hi hξ hγ hg' hy)))

end SHEUnified.DC30
end
#check SHEUnified.DC30.white_likelihood
#print axioms SHEUnified.DC30.white_likelihood
#check SHEUnified.DC30.jump_likelihood
#print axioms SHEUnified.DC30.jump_likelihood
