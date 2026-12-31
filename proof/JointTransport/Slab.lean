import JointTransport.Fields

/- Conditional assembly for the original arbitrary 0 < t < 1 and
arbitrary compact spatial window, not just the downstream integer slabs. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical

universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s : ℝ} {I : Set ℝ}
  {Φ : FM → ℝ} {G : Measure ℝ → ℝ}

def diagonalSlices (k t : ℝ) (w : ℕ → Pair.{v} i γ L) : Prop :=
  ∀ s ∈ Ioo (0:ℝ) t, ∃ Q : ℕ → ProbabilityMeasure Slice,
    (∀ n, records k s (w n) (Q n)) ∧
    ∀ (m : ℕ) (j : ℕ → ℕ), Tendsto j atTop atTop →
      ∃ (u : ℕ → ℕ) (R : ProbabilityMeasure (Cut m)), StrictMono u ∧
        Tendsto (fun n => (Q (j (u n))).map (project m)) atTop (𝓝 R) ∧ Diagonal R

theorem to_diagonalSlices (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (ext : Extends Φ G) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1)
    (w : ℕ → Pair.{v} i γ L)
    (hd : Tendsto (fun n => loss Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0))
    (abs : absorbedInput.{v} i γ L (powerIndex (orderedAlpha i) γ) t Φ G)
    (compact : compactSlices (powerIndex (orderedAlpha i) γ) t w) :
    diagonalSlices (powerIndex (orderedAlpha i) γ) t w := by
  intro s hs
  obtain ⟨Q,readings,tight⟩ := compact s hs
  refine ⟨Q,readings,fun m j hj => ?_⟩
  obtain ⟨u,R,hu,lim,d⟩ := diagonal_subsequence hg e ext hl ht hs w hd abs Q readings tight j hj
  exact ⟨u,R.map (project m),hu,ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ R lim (project_cont m),d m⟩

theorem positive_slice_limit (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (hp : 0 < γ) (ht : t ∈ Ioo (0:ℝ) 1) (hi : IsCompact I)
    (w : ℕ → Pair.{v} i γ L) (d : diagonalSlices k t w)
    (hs : s ∈ Ioo (0:ℝ) t) (common : ∀ n, current (w n) s) :
    Tendsto (fun n => sliceMean I (w n) s) atTop (𝓝 0) := by
  obtain ⟨Q,q,lim⟩ := d s hs
  obtain ⟨m,sub⟩ := cover_window hi (spatial s)
  have lt := hs.2.trans ht.2
  refine tendsto_of_subseq_tendsto fun j hj => ?_
  obtain ⟨u,R,_,hu,hr⟩ := lim m j hj
  refine ⟨u,?_⟩
  have eq (n : ℕ) := slice_eq hg hp hi lt (common n) (q n) sub
  simp only [eq]
  exact observable_limit hi hp (spatial_ne lt) sub hu hr

def slabMean (t : ℝ) (I : Set ℝ) (w : Pair.{v} i γ L) :=
  ∫ a, ∫ s in Ioo (0:ℝ) t, ∫ x in I,
    min 1 (|(w.u s.toNNReal a x : ℝ) - (w.v s.toNNReal a x : ℝ)| ^ γ) ∂volume ∂volume ∂w.P

theorem slab_fubini (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (hp : 0 < γ) (hi : IsCompact I) (w : Pair.{v} i γ L) (t : ℝ) :
    slabMean t I w = ∫ s in Ioo (0:ℝ) t, sliceMean I w s := by
  have integrable : Integrable (Function.uncurry (rawSlice I w))
      ((volume.restrict (Ioo (0:ℝ) t)).prod w.P) :=
    (integrable_const (volume.real I)).mono' (raw_meas hg hp w I).aestronglyMeasurable
      (ae_of_all _ fun p => raw_bound hi w p.1 p.2)
  exact (integral_integral_swap integrable).symm

theorem rigid_slice_discrepancy (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (hi : IsCompact I)
    (w : ℕ → Pair.{v} i γ L) (d : diagonalSlices k t w) :
    Tendsto (fun n => slabMean t I (w n)) atTop (𝓝 0) := by
  have pa : 0 < orderedAlpha i := by
    cases i with
    | none => exact (by norm_num : (0:ℝ) < 2)
    | some a => exact zero_lt_one.trans a.property.1
  have hp := (one_div_pos.mpr pa).trans_le hg.1
  have z : Tendsto (fun n => ∫ s in Ioo (0:ℝ) t, sliceMean I (w n) s) atTop
      (𝓝 (∫ _s in Ioo (0:ℝ) t, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => volume.real I)
    · intro n
      exact ((raw_meas hg hp (w n) I).stronglyMeasurable.integral_prod_right
        (ν:=(w n).P)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      refine ae_of_all _ fun s => ?_
      unfold sliceMean
      refine (norm_integral_le_of_norm_le_const (C:=volume.real I)
        (ae_of_all _ (raw_bound hi (w n) s))).trans ?_
      simp
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=t)),
        common_times hg w t] with s hs h
      exact positive_slice_limit hg hp ht hi w d hs h
  simp only [integral_zero] at z
  exact z.congr' (Eventually.of_forall fun n => (slab_fubini hg hp hi (w n) t).symm)

/-- Only the input from the spectral, box-tightness and absorbed-identity
problems is conditional. The sequence may change the filtered space at each n. -/
theorem rigid_common_noise (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (ext : Extends Φ G) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1)
    (abs : absorbedInput.{v} i γ L (powerIndex (orderedAlpha i) γ) t Φ G)
    (tight : ∀ w : ℕ → Pair.{v} i γ L, compactSlices (powerIndex (orderedAlpha i) γ) t w) :
    (∀ w : Pair.{v} i γ L, 0 ≤ loss Φ (powerIndex (orderedAlpha i) γ) ρ t w) ∧
    ∀ w : ℕ → Pair.{v} i γ L,
      Tendsto (fun n => loss Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n => slabMean t I (w n)) atTop (𝓝 0) := by
  refine ⟨fun w => (rigid_martingale_pair_gap hg e hl ht w).1,fun w hd I hi => ?_⟩
  exact rigid_slice_discrepancy hg ht hi w (to_diagonalSlices hg e ext hl ht w hd abs (tight w))

theorem rigid_slab_sequence (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (ext : Extends Φ G) (hl : 0 < L)
    (abs : absorbedInput.{v} i γ L (powerIndex (orderedAlpha i) γ) (401/402) Φ G)
    (tight : ∀ w : ℕ → Pair.{v} i γ L,
      compactSlices (powerIndex (orderedAlpha i) γ) (401/402) w) :
    (∀ w : Pair.{v} i γ L, 0 ≤ loss Φ (powerIndex (orderedAlpha i) γ) ρ (401/402) w) ∧
    ∀ w : ℕ → Pair.{v} i γ L,
      Tendsto (fun n => loss Φ (powerIndex (orderedAlpha i) γ) ρ (401/402) (w n)) atTop (𝓝 0) →
      ∀ m : ℕ, Tendsto (fun n => slabMean (401/402) (window m) (w n)) atTop (𝓝 0) := by
  have h := rigid_common_noise hg e ext hl (by constructor <;> norm_num : (401/402:ℝ) ∈ Ioo 0 1) abs tight
  exact ⟨h.1,fun w hd m => h.2 w hd (window m) isCompact_Icc⟩

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.to_diagonalSlices
#print axioms Unified.JointTransport.Rigidity.to_diagonalSlices
#check @Unified.JointTransport.Rigidity.positive_slice_limit
#print axioms Unified.JointTransport.Rigidity.positive_slice_limit
#check @Unified.JointTransport.Rigidity.slab_fubini
#print axioms Unified.JointTransport.Rigidity.slab_fubini
#check @Unified.JointTransport.Rigidity.rigid_slice_discrepancy
#print axioms Unified.JointTransport.Rigidity.rigid_slice_discrepancy
#check @Unified.JointTransport.Rigidity.rigid_common_noise
#print axioms Unified.JointTransport.Rigidity.rigid_common_noise
#check @Unified.JointTransport.Rigidity.rigid_slab_sequence
#print axioms Unified.JointTransport.Rigidity.rigid_slab_sequence
