import Unified.Local17.PhysicalExtraction

/-! From access at one discrete scale to positiveBoxes (QuarterCut).
Only the genuine finite-test hitting probability is a law input.
The target, neighbourhood and pointwise lower bound are constructed. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

def neighborhood {m : ℕ} (g : Fin m → ℝ → ℝ) (π : State) (δ : ℝ) : Set FM :=
  {ν | |moment ν 128 - Y π| < δ ∧
    ∀ i, |(∫ x, g i x ∂(ν : Measure ℝ)) - test (g i) π| < δ}

open scoped ContDiff in
def zoomAccess (K : Law) (k b : ℝ) : Prop :=
  ∀ (L : ℝ), 0 < L → (box Y Z L).Nonempty → ∀ (π : State)
    (m : ℕ) (g : Fin m → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (g i)) →
    (∀ i, HasCompactSupport (g i)) → ∀ δ : ℝ, 0 < δ →
    ∃ p : ℝ, 0 < p ∧ ∀ μ ∈ box Y Z L, ENNReal.ofReal p ≤
      K (1-b).toNNReal μ.val (focus b k 0 ⁻¹' neighborhood g π δ)

def positiveBoxes (Φ : FM → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ a : ℝ, 0 < a ∧ ∀ ν : FM,
    L⁻¹ ≤ moment ν 1 ∧ moment ν 128 ≤ L → a ≤ Φ ν

variable {K : Law} {k b r θ : ℝ} {F : State → ℝ}

theorem access_to_level (access : zoomAccess K k b)
    (vague : testSmoothing (transition K k b) θ) (hr : 0 < r)
    (lim : discreteLimit K k b r θ F) {L : ℝ} (hL : 0 < L) (ne : (box Y Z L).Nonempty) :
    ∃ a p : ℝ, 0 < a ∧ 0 < p ∧ ∀ μ ∈ box Y Z L,
      ENNReal.ofReal p ≤ transition K k b μ {ν | a ≤ F ν} := by
  obtain ⟨_,mf,one,⟨S,hs,osc⟩,_,eig,_⟩ := lim
  have high : ∃ π, 0 < F π := by
    by_contra! h
    have lt : (1:ℝ) ≤ 0 := by
      apply one.2
      rintro _ ⟨μ,rfl⟩
      simp [le_antisymm (h μ) (eig μ).1]
    exact one_pos.not_ge lt
  obtain ⟨π,hπ⟩ := high
  have bd : CombinedBound V (modulus Y cost θ) F (1+S) := by
    refine ⟨1,S,zero_le_one,hs,le_rfl,fun μ => ?_,osc⟩
    rw [one_mul, abs_of_nonneg (eig μ).1]
    exact (eig μ).2.1
  have yp' := yp π
  obtain ⟨m,g,δ,dp,cg,sg,close⟩ := vague (fun _ => F) (1+S) (fun _ => mf) (fun _ => bd)
    (Y π + 1) (by positivity) (r * (F π / 2)) (by positivity)
  let ε := min δ (min (Y π) 1)
  have ep : 0 < ε := lt_min dp (lt_min yp' one_pos)
  obtain ⟨p,hp,hits⟩ := access L hL ne π m g cg sg ε ep
  refine ⟨F π/2,p,half_pos hπ,hp,fun μ hμ => ?_⟩
  let A := {ν | F π/2 ≤ F ν}
  have ma : MeasurableSet A := measurableSet_le measurable_const mf
  have sub : neighborhood g π ε ⊆ Subtype.val '' A := by
    intro ν hν
    obtain ⟨e,t⟩ := hν
    have e' := lt_min_iff.mp (lt_min_iff.mp e).2
    have nz : ν ≠ 0 := by
      intro h
      have w := e'.1
      rw [h, moment_zero, zero_sub, abs_neg, abs_of_pos yp'] at w
      exact lt_irrefl _ w
    let x : State := ⟨ν,nz⟩
    have hx : Y x ≤ Y π + 1 := by
      change moment ν 128 ≤ Y π + 1
      linarith [(abs_lt.mp e'.2).2]
    have d := close x hx π (le_add_of_nonneg_right zero_le_one)
      (fun i => (lt_min_iff.mp (t i)).1) 0
    rw [(eig x).2.2.2, (eig π).2.2.2] at d
    refine ⟨x, ?_, rfl⟩
    change F π / 2 ≤ F x
    apply le_of_mul_le_mul_left _ hr
    linarith [(abs_le.mp d).1]
  change ENNReal.ofReal p ≤ transition K k b μ A
  rw [transition, Kernel.comapRight_apply' _ _ _ ma, Kernel.comap_apply,
    Kernel.map_apply _ (focus_meas _ _ _), Measure.map_apply (focus_meas _ _ _)
      ((MeasurableEmbedding.subtypeVal nonzero_meas).measurableSet_image.mpr ma)]
  exact (hits μ hμ).trans (measure_mono (preimage_mono sub))

theorem positive_boxes (access : zoomAccess K k b)
    (vague : testSmoothing (transition K k b) θ) (hr : 0 < r)
    (law : ∀ μ, heatRead K b μ) (lim : discreteLimit K k b r θ F) :
    positiveBoxes (restoreZero 0 F) := by
  intro L hL
  have nz (ν : FM) (h : L⁻¹ ≤ moment ν 1) : ν ≠ 0 := by
    intro e
    rw [e, moment_zero] at h
    exact (inv_pos.mpr hL).not_ge h
  by_cases ne : (box Y Z L).Nonempty
  · obtain ⟨a,p,ha,hp,hits⟩ := access_to_level access vague hr lim hL ne
    obtain ⟨_,mf,_,_,_,eig,_⟩ := lim
    refine ⟨a*p/r,by positivity,fun ν hν => ?_⟩
    let μ : State := ⟨ν,nz ν hν.1⟩
    have hμ : μ ∈ box Y Z L := ⟨hν.2,hν.1⟩
    let Q := transition K k b μ
    have mass : Q univ ≤ 1 := subprob (fun x => (law x.val).1) k μ
    let _ : IsFiniteMeasure Q := ⟨mass.trans_lt ENNReal.one_lt_top⟩
    let A := {x | a ≤ F x}
    have ma : MeasurableSet A := measurableSet_le measurable_const mf
    have mp : p ≤ Q.real A := by
      have u := ENNReal.toReal_mono (measure_ne_top Q A) (hits μ hμ)
      rwa [ENNReal.toReal_ofReal hp.le] at u
    have i : Integrable F Q := (eig μ).2.2.1
    have lower : a * Q.real A ≤ ∫ x in A, F x ∂Q :=
      setIntegral_ge_of_const_le_real ma (measure_ne_top _ _) (fun _ h => h) i.integrableOn
    change a*p/r ≤ restoreZero 0 F μ.val
    rw [restoreZero_val, div_le_iff₀' hr, ← (eig μ).2.2.2]
    exact (mul_le_mul_of_nonneg_left mp ha.le).trans (lower.trans
      (setIntegral_le_integral i (ae_of_all _ fun x => (eig x).1)))
  · exact ⟨1,one_pos,fun ν hν => (ne ⟨⟨ν,nz ν hν.1⟩,hν.2,hν.1⟩).elim⟩

end Unified.Local17.Physical
