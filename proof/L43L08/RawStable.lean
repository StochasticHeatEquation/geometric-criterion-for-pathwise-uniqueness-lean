import L43.Comparison
import Unified.Local16.StrongCoefficient
import Unified.Theory10.EquationField
import Unified.ConvObservation

/-! The difference is real valued. No measure-valued difference process
or prior field order is used in this step. The source is inserted after
the noise through the strict inequality in beforeInput. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Conv
namespace DotCM.Order43
open Unified Unified.Stable Unified.Theory10 Unified.Couple.Lip
open Unified.DotTakeover Unified.DotTakeover.L44
open Unified.Theory11 Unified.Theory11.BandClosure Unified.Theory11.Restart43
open SHEUnified.R2
open Unified.Local16.Strong (Fixed amplitude_lip)
open SHEClosed.Actual (amplitude amplitude_pred)
set_option maxHeartbeats 1900000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α : Index} {D : MarkedPRM α P F} {n : ℕ} {T : ℝ≥0}
    {γ : ℝ} {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {M N : ℝ≥0 → Ω → Conv.Space}

theorem time_dominated (T : ℝ≥0) : Clock.spaceTime T ≤ (volume : Measure (ℝ × ℝ)) := by
  rw [Conv.spaceTime_eq]
  exact Measure.restrict_le_self

omit [IsProbabilityMeasure P] in
theorem to_box {d : ℝ≥0 → Ω → ℝ → ℝ}
    (h : ∀ᵐ ω ∂P, MemLp (slice d ω) 2 (Clock.spaceTime T)) : Square P T univ d := by
  filter_upwards [h] with ω hw
  rw [← real_time_strip T] at hw
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  rw [(he.prodMap (MeasurableEmbedding.id (α := ℝ))).memLp_map_measure_iff] at hw
  change MemLp (fun p : ℝ≥0 × ℝ => d p.1 ω p.2) 2 (box T univ)
  simpa [Function.comp_def,slice] using hw

/- Recover square integrability of the signed candidate directly from
the true free solution with the same input and its two Hilbert noises. -/
omit [F.IsComplete P] [F.IsRightContinuous] in
theorem signed_square {c d w : ℝ≥0 → Ω → ℝ → ℝ} {G : Ω → ℝ × ℝ → ℝ}
    (hw : Unified.Theory10.Full D (stableHeat none) T univ c w G)
    (J : Ω → Conv.Space)
    (hd : ∀ᵐ ω ∂P, ∀ᵐ x ∂Clock.spaceTime T, slice d ω x = G ω x + J ω x) :
    Square P T univ d := by
  obtain ⟨K,_,hk⟩ := hw.2.2 T le_rfl
  have hsq := (white_local_mem hw.1 hw.2.1).2
  apply to_box
  filter_upwards [hsq,hk,hd] with ω hs he hf
  have e : slice d ω =ᵐ[Clock.spaceTime T] (slice w ω - ⇑(K T ω) + ⇑(J ω)) := by
    filter_upwards [he,hf] with p hp hq
    simp only [Pi.add_apply,Pi.sub_apply,hp,hq,add_sub_cancel_right]
  exact (memLp_congr_ae e).mpr ((hs.sub
    ((Lp.memLp (K T ω)).mono_measure (time_dominated T))).add
    ((Lp.memLp (J ω)).mono_measure (time_dominated T)))

/-- The competitor is a signed field only. The terminal-state part of
stable uniqueness is deliberately not used to assert positivity. -/
theorem stable_raw (D : MarkedPRM α P F) (B : Inserts F n)
    {c d : ℝ≥0 → Ω → ℝ → ℝ} {U : Set ℝ} {L : ℝ}
    (hU : MeasurableSet U) (hb : Bornology.IsBounded U)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hc : ∀ t ω x, 0 ≤ c t ω x ∧ c t ω x ≤ L ∧ (x ∉ U → c t ω x = 0))
    (pd : PredictableField F d)
    (j : Tail.Jump Conv.basis D (drive (stableHeat none) T c d) 0 T univ M)
    (eq : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      slice d ω p = givenField (T := T) none (fun _ => 0) (.inserted .empty B) ω p + M T ω p) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ slice d ω p) ∧
    (∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T → 0 ≤ d p.1 ω p.2.1) := by
  have zero : Measurable[F 0] (fun _ : Ω => (0 : FiniteMeasure ℝ)) := measurable_const
  obtain ⟨_,w,_,Y,_,hw,_⟩ := Signed43.tables D hU hb (I := (0,1)) (T := T)
    (noneInserted F) B pc hL
    (ae_of_all _ fun ω => ae_of_all _ fun p => hc p.1 ω p.2) zero zero
    (ae_of_all _ fun _ i => Fin.elim0 i) (ae_of_all _ fun _ => le_rfl)
    (Signed43.empty_below B)
  have hf : HorizonFull D (stableHeat none) T univ c d
      (givenField (T := T) none (fun _ => 0) (.inserted .empty B)) :=
    ⟨pd,signed_square hw.2.1 (M T) eq,M,
     univ_band D (fun _ _ x hn => (hn (mem_univ x)).elim) j,eq⟩
  have e := (hw.2.2.2.2.2 T le_rfl d hf).1
  constructor
  · filter_upwards [e,hw.2.2.1] with ω h k
    rw [← real_time_strip T]
    have he := NNReal.isEmbedding_coe.measurableEmbedding
      (by rw [NNReal.range_coe]; exact measurableSet_Ici)
    apply (he.prodMap (MeasurableEmbedding.id (α := ℝ))).ae_map_iff.mpr
    filter_upwards [h,k] with p hp kp
    have hj : 0 ≤ d p.1 ω p.2 := le_trans kp.1 hp.le
    simpa [slice,Prod.map] using hj
  filter_upwards [predictable_equal_at_atoms D hw.2.1.1 pd e,hw.2.2.2.1] with ω h k p hn ht
  rw [← h p hn ht]
  exact (k p hn ht).1

end DotCM.Order43
