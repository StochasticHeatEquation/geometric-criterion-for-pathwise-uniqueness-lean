import L43.WhiteAll

/-! Spatial L² representatives of a jointly measurable, adapted real
density. No adapted product sigma-field is required of the raw density.
Measurability at one time follows by testing against each fixed L² vector. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.White43
open Unified Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2 Unified.Theory10.Window
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1400000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {T t : ℝ≥0}
    {O O' : Option (ℝ × ℝ)} {hO : ValidDomain O} {I : ℝ × ℝ}
    {L M : ℝ} {c b u v : ScalarField Ω} {f g : ℝ → ℝ}
    {ξ ν : Ω → FiniteMeasure ℝ} {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {Z : (ℝ → ℝ) → Ω → ℝ} {σ : Ω → ℝ≥0}
variable [F.IsComplete P] [F.IsRightContinuous]
open scoped AnyRank.Stability
open OrderChain.Rank (H)
open AnyRank.Caps (asRow asRow_meas)
open Unified.DotTakeover.L44 (Emission noneInserted duration)
variable {q r : Emission Ω} {a : Ω → ℝ → H} {y : Ω → Plane → ℝ}

omit [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem known_ae {E : Type*} [MeasurableSpace E] {x y : Ω → E}
    (hx : Measurable[F t] x) (he : x =ᵐ[P] y) : Measurable[F t] y := by
  intro A hA
  have hn (S : Set Ω) (hs : ∀ ω ∈ S, x ω ≠ y ω) : MeasurableSet[F t] S := by
    apply Filtration.IsComplete.measurableSet_of_null (μ:=P)
    exact measure_mono_null (show S ⊆ {ω | ¬ x ω = y ω} from fun ω h => hs ω h)
      (ae_iff.mp he)
  have ha := hn ((x ⁻¹' A) \ (y ⁻¹' A)) fun ω h e => h.2 (show y ω ∈ A from e ▸ h.1)
  have hb := hn ((y ⁻¹' A) \ (x ⁻¹' A)) fun ω h e => h.2 (show x ω ∈ A from e.symm ▸ h.1)
  rw [show y ⁻¹' A = ((x ⁻¹' A) \ ((x ⁻¹' A) \ (y ⁻¹' A))) ∪ ((y ⁻¹' A) \ (x ⁻¹' A)) by
    ext ω; simp only [mem_union,Set.mem_sdiff]; tauto]
  exact ((hx hA).diff ha).union hb

def rows (q : Emission Ω) (ω : Ω) (s : ℝ) : H :=
  asRow (fun z => q (ω, s.toNNReal, z))

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem joint_rows (hq : Density F P T q) : Measurable (Function.uncurry (rows q)) := by
  exact asRow_meas (v:=fun p : Ω × ℝ => fun z => q (p.1,p.2.toNNReal,z))
    (hq.meas.comp (measurable_fst.fst.prodMk
      ((measurable_real_toNNReal.comp measurable_fst.snd).prodMk measurable_snd)))

omit [F.IsRightContinuous] in
theorem known_rows (hq : Density F P T q) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) (T:ℝ)) :
    Measurable[F s.toNNReal] (fun ω => rows q ω s) := by
  classical
  let w := fun p : Ω × ℝ => q (p.1,s.toNNReal,p.2)
  have hm : Measurable w := hq.meas.comp (measurable_fst.prodMk
    (measurable_const.prodMk measurable_snd))
  have ha (z : ℝ) : Measurable[F s.toNNReal] (fun ω => w (ω,z)) :=
    hq.known _ (Real.toNNReal_le_iff_le_coe.mpr hs.2) _
  have hs' : MeasurableSet[F s.toNNReal] {ω | MemLp (fun z => w (ω,z)) 2 volume} := by
    obtain ⟨V,hV,eV⟩ := DotTakeover.L44.cost_version (P:=P) (ν:=volume) (F.le s.toNNReal)
      (hm.pow_const (2:ℕ)) (ae_of_all _ fun z => (ha z).pow_const (2:ℕ))
    have h : Measurable[F s.toNNReal] (fun ω => ∫⁻ z, ‖w (ω,z) ^ 2‖ₑ) := known_ae hV eV.symm
    rw [show {ω | MemLp (fun z => w (ω,z)) 2 volume} = {ω | (∫⁻ z, ‖w (ω,z) ^ 2‖ₑ) < ∞} by
      ext ω
      have hz : Measurable (fun z => w (ω,z)) := hm.comp (measurable_const.prodMk measurable_id)
      simp only [mem_ofPred_eq,memLp_two_iff_integrable_sq hz.aestronglyMeasurable]
      exact ⟨fun i => hasFiniteIntegral_iff_eNorm.mp i.2,
        fun i => ⟨(hz.pow_const 2).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr i⟩⟩]
    exact measurableSet_lt h measurable_const
  refine @Spatial.weak Ω (F s.toNNReal) (fun ω => rows q ω s) ?_
  intro x
  obtain ⟨V,hV,eV⟩ := DotTakeover.L44.real_version (P:=P) (ν:=volume) (F.le s.toNNReal)
    (((Lp.stronglyMeasurable x).measurable.comp measurable_snd).mul hm)
    (ae_of_all _ fun z => (ha z).const_mul (x z))
  refine known_ae (P:=P) (hV.indicator hs') ?_
  filter_upwards [eV] with ω he
  by_cases h : MemLp (fun z => w (ω,z)) 2 volume
  · rw [indicator_of_mem h,← he,L2.inner_def]
    apply integral_congr_ae
    have e : ⇑(rows q ω s) =ᵐ[volume] fun z => w (ω,z) := by
      unfold rows asRow
      rw [dite_eq_left h]
      exact h.coeFn_toLp
    filter_upwards [e] with z hz
    rw [Real.inner_apply,hz]
    rfl
  rw [indicator_of_notMem h,rows,asRow,dite_eq_right h,inner_zero_right]

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.known_rows
