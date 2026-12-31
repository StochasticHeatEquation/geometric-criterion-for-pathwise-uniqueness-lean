import QZCertificateReturn
import QZJointReturn
import QZFull
import L14Increment.Original

/-! The R29 spectral conclusion and quantitative return use exactly the
same law, exponent, eigenfunction and extension.  No numerical data are
reconstructed here.  The sole input outside the original parameter range
is the single joint record from the certificate-instance statement. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical
open SHEUnified SHEUnified.Group12 SHEUnified.SpectralV11
namespace Unified.QuantZoom.R29
universe v
variable {α γ j ρ : ℝ} {K : Law} {F : FM → ℝ} {G : Measure ℝ → ℝ}

/-- Recover the very same spectral witness from the literal R29 output.
In particular, there is no second choice of a strictly positive exponent. -/
theorem witness_from_spectrum
    (a : actualLaw.{0} K α γ)
    (uniq : ∀ J, actualLaw.{v} J α γ → J = K)
    (solutions : EverySolution.{v} K α γ)
    (spec : Bounds K (powerIndex α γ) ρ F G) :
    PaperWitness.{v} α γ K ρ F G := by
  obtain ⟨r,m,z,dom,nrm,pos,eig,upper,hit,returns,prices,agrees,levels,
    holder,_,off,square⟩ := spec
  refine ⟨a,uniq,?_,?_,nrm,by norm_num,agrees,?_,?_⟩
  · intro i e Ω ms P pr W rc cp μ X sol
    have f := solutions i e sol
    exact ⟨f.1,f.2.1⟩
  · have hh : ZoomHits.H K 1 = HOne K := by
      funext μ
      rw [ZoomHits.H,HOne,Theory11.SpectralCover.driver_unit_many]
    rw [← giry_eq_weak] at m
    refine ⟨r,m,z,dom,?_,?_,fun b hb μ => (eig b hb μ).2.2.2,holder,square,
      upper,returns,?_,?_,?_,ZoomAccess.actual_each a⟩
    · let : Nonempty State := inhabited_state
      have hV : ∀ μ : State, 0 < V μ := weight_pos yp zn (1/4) 8
      have eq (μ : State) : |F μ.val| / V μ = F μ.val / wide μ.val := by
        rw [abs_of_nonneg (dom μ.val).1,weight_formula]
        rfl
      unfold HasWeightedNorm
      simp only [eq]
      rw [← nrm]
      apply isLUB_ciSup
      refine ⟨1,?_⟩
      rintro _ ⟨μ,rfl⟩
      have p : 0 < wide μ.val := (hV μ).trans_eq (weight_formula μ)
      exact (div_le_iff₀ p).mpr (by rw [one_mul]; exact (dom μ.val).2)
    · intro L hl
      by_cases ne : (Physical.region L).Nonempty
      · refine ⟨_,(pos L hl ne).1,fun μ h => csInf_le ?_ ⟨μ,h,rfl⟩⟩
        refine ⟨0,?_⟩
        rintro _ ⟨ν,_,rfl⟩
        exact (dom ν).1
      exact ⟨1,zero_lt_one,fun μ h => (ne ⟨μ,h⟩).elim⟩
    · obtain ⟨b,M,_,hb,hm,bd⟩ := off
      have e : b = 1/1024 := by rw [hb]; norm_num
      rw [e] at bd
      refine ⟨M,hm,fun μ h => ?_⟩
      have hbd := bd μ
      rw [indicator_of_mem (show μ ∈ (Physical.region M)ᶜ from h)] at hbd
      exact hbd
    · rw [hh]
      exact hit
    · intro L hl
      have e : lateBox L = Physical.region L := by ext μ; exact and_comm
      rw [hh,e]
      exact fun ne => (pos L hl ne).2
  · intro L s x t
    let := R5B.levelMetric L
    exact (continuous_iff_seqContinuous.mp (levels L))
      ((R5B.vague_level_metric_equiv L s x).mpr t)
  · intro D hd
    obtain ⟨C,hC,p⟩ := prices D hd
    exact ⟨C,hC,fun l hl m hm b hb μ => (p l hl m hm b hb μ).2⟩

/-- Specialization of the R29 shape interface to the single full record. -/
theorem at_witness (record : Nonempty L29Dual.JointRecord)
    (ha : 1 < α) (hu : α ≤ 2) (hj : 1 ≤ j) (ht : j < 3*(α-1)/2)
    (w : PaperWitness.{v} α (j/α) K ρ F G) :
    let k := (3-α)/(2*(α-j))
    (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
    (Real.sqrt (3/2)-1/2 ≤ k → k ≤ 3/4 → 9*k-13/2 < ρ) :=
  quantitative_return_shape_at_witness ha hu hj ht
    (L18Finite.shape_of_instance record ha hu hj ht) w

/-- The bound holds for the literal spectral output already in hand. -/
theorem at_spectrum (record : Nonempty L29Dual.JointRecord)
    (ha : 1 < α) (hu : α ≤ 2) (hj : 1 ≤ j) (ht : j < 3*(α-1)/2)
    (a : actualLaw.{0} K α (j/α))
    (uniq : ∀ J, actualLaw.{v} J α (j/α) → J = K)
    (solutions : EverySolution.{v} K α (j/α))
    (spec : Bounds K (powerIndex α (j/α)) ρ F G) :
    let k := (3-α)/(2*(α-j))
    (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
    (Real.sqrt (3/2)-1/2 ≤ k → k ≤ 3/4 → 9*k-13/2 < ρ) :=
  at_witness record ha hu hj ht (witness_from_spectrum a uniq solutions spec)

/-- For the fixed driver, retain all the R29 conclusions and both estimates. -/
theorem fixed (record : Nonempty L29Dual.JointRecord)
    (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    let K := orderedKernel.{v} i hg
    let k := powerIndex (orderedAlpha i) γ
    ∃ (ρ : ℝ) (F : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} (orderedAlpha i) γ K ρ F G ∧
      EverySolution.{v} K (orderedAlpha i) γ ∧ Bounds K k ρ F G ∧
      IndicatorAccess.{v} K k ∧ L14Increment.rigidData.{v} i hg ρ F ∧
      (∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K k b) ∧
      (∀ μ : FM, μ ≠ 0 → ∀ a b D : ℝ, 0 < a → a < b → 128 ≤ D →
        ∃ C : ℝ, 0 < C ∧ Theory05.ZoomWindow.{v} K (orderedAlpha i) γ μ ρ D a b C) ∧
      (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
      (Real.sqrt (3/2)-1/2 ≤ k → k ≤ 3/4 → 9*k-13/2 < ρ) := by
  intro K k
  obtain ⟨r,H,E,w,sol,bounds,access,rigid,sm⟩ := SpectralV11.fixed.{v} i hg
  exact ⟨r,H,E,w,sol,bounds,access,rigid,sm,fun _ hm => zoom_from_paper w hm,
    quantitative_return_of_joint (record.map L18Finite.ofJoint) w⟩

/-- A closed statement over all original parameters, without a spectrum argument. -/
def Original : Prop :=
  ∀ α j : ℝ, 1 < α → α ≤ 2 → 1 ≤ j → j < 3*(α-1)/2 →
    let k := (3-α)/(2*(α-j))
    ∃ (K : Law) (ρ : ℝ) (F : FM → ℝ) (G : Measure ℝ → ℝ),
      actualLaw.{0} K α (j/α) ∧ (∀ J, actualLaw.{v} J α (j/α) → J = K) ∧
      EverySolution.{v} K α (j/α) ∧ Bounds K k ρ F G ∧
      IndicatorAccess.{v} K k ∧
      (∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K k b) ∧
      PaperWitness.{v} α (j/α) K ρ F G ∧
      (∀ μ : FM, μ ≠ 0 → ∀ a b D : ℝ, 0 < a → a < b → 128 ≤ D →
        ∃ C : ℝ, 0 < C ∧ Theory05.ZoomWindow.{v} K α (j/α) μ ρ D a b C) ∧
      (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
      (Real.sqrt (3/2)-1/2 ≤ k → k ≤ 3/4 → 9*k-13/2 < ρ)

/-- Supply precisely the original certificate-instance proof once, before α,j. -/
theorem ready (record : Nonempty L29Dual.JointRecord) : Original.{v} := by
  intro α j ha hu hj ht k
  have hp := zero_lt_one.trans ha
  have hg : 1/α ≤ j/α ∧ j/α < 1 :=
    ⟨div_le_div_of_nonneg_right hj hp.le,(div_lt_one hp).2 (by linarith)⟩
  obtain ⟨K,r,H,E,a,uniq,sol,bounds,access,sm⟩ := SpectralV11.original.{v} ⟨ha,hu⟩ hg
  have w := witness_from_spectrum a uniq sol bounds
  have e : powerIndex α (j/α) = k := by
    rw [powerIndex,mul_div_cancel₀ j hp.ne']
  rw [e] at bounds access sm
  exact ⟨K,r,H,E,a,uniq,sol,bounds,access,sm,w,fun _ hm => zoom_from_paper w hm,
    at_witness record ha hu hj ht w⟩

/-- A concrete record can be applied directly, without a second selection. -/
theorem of_record (record : L29Dual.JointRecord) : Original.{v} := ready ⟨record⟩

end Unified.QuantZoom.R29
end
