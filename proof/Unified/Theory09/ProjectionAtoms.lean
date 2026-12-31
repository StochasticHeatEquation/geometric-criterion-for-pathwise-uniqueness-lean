import Unified.Theory09.CompensatedAtoms

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}

def atMark (X : Paths.Process Ω) (f : ℝ → ℝ) (ω : Ω) (p : Point) :=
  Gaussian.pair (X p.1 ω) f

def beforeMark (X : Paths.Process Ω) (f : ℝ → ℝ) (ω : Ω) (p : Point) :=
  Gaussian.pair (Function.leftLim (fun t => X t ω) p.1) f

theorem drift_cont_left {b : ℝ → ℝ} {t : ℝ≥0}
    (hb : IntegrableOn b (Ioc (0:ℝ) (t:ℝ)) volume) :
    Tendsto (fun s : ℝ≥0 => ∫ r in Ioc (0:ℝ) (s:ℝ), b r) (𝓝[<] t)
      (𝓝 (∫ r in Ioc (0:ℝ) (t:ℝ), b r)) := by
  have hi : IntegrableOn b (Icc (0:ℝ) (t:ℝ)) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hb
  have ht : Tendsto NNReal.toReal (𝓝[<] t) (𝓝[Icc (0:ℝ) (t:ℝ)] (t:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(NNReal.continuous_coe.tendsto t).mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ⟨NNReal.coe_nonneg _,(show s < t from hs).le⟩
  exact (intervalIntegral.continuousOn_primitive hi (t:ℝ) (show (t:ℝ) ∈ Icc (0:ℝ) t from
    ⟨NNReal.coe_nonneg _,le_rfl⟩)).tendsto.comp ht

variable [F.IsComplete P] [F.IsRightContinuous]

/-- All positive atoms, including an atom on a stopping boundary. -/
theorem projection_atoms (S : LocalSolution D γ μ X u) (hf : Gaussian.IsTest f) :
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 →
      atMark X f ω p = beforeMark X f ω p + markField γ u f ω p := by
  obtain ⟨I,hI,_,_,hc,he⟩ := S.test_version hf
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [he,S.paths.cadlag,hz,ae_all_iff.mpr fun n : ℕ =>
    compensated_atoms hI hc n] with ω hw hd hzero hu
  intro p hp
  have ht : 0 < p.1 := lt_of_le_of_ne bot_le fun h => hp
    (measure_mono_null (singleton_subset_iff.mpr h.symm) hzero)
  have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  obtain ⟨n,hn⟩ := exists_nat_gt p.1
  have hj := MarkedPRM.forall_atoms_of_ae (hu n) p hp hn.le
  have h₁ := ((pair_cont hf).tendsto _).comp (hd.tendsto_nhdsLT_leftLim p.1)
  have h₂ := (tendsto_const_nhds (x := Gaussian.pair μ f) |>.add
    ((drift_cont_left (hw p.1).1).const_mul (1/2:ℝ))).add
      ((hc ω).tendsto_nhdsLT_leftLim p.1)
  have heq := tendsto_nhds_unique h₁ (h₂.congr' (.of_forall fun r => (hw r).2.symm))
  unfold atMark beforeMark
  rw [(hw p.1).2,heq,← hj]
  ring

theorem projection_product_jump (S : LocalSolution D γ μ X u)
    (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g) :
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 →
      atMark X f ω p * atMark X g ω p - beforeMark X f ω p * beforeMark X g ω p =
        beforeMark X f ω p * markField γ u g ω p +
        beforeMark X g ω p * markField γ u f ω p +
        markField γ u f ω p * markField γ u g ω p := by
  filter_upwards [projection_atoms S hf,projection_atoms S hg] with ω h₁ h₂ p hp
  rw [h₁ p hp,h₂ p hp]
  ring

theorem projection_exp_jump (S : LocalSolution D γ μ X u) (hf : Gaussian.IsTest f) :
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 →
      Real.exp (-atMark X f ω p) - Real.exp (-beforeMark X f ω p) +
        Real.exp (-beforeMark X f ω p) * markField γ u f ω p =
        Real.exp (-beforeMark X f ω p) * Laplace.psi (markField γ u f ω p) := by
  filter_upwards [projection_atoms S hf] with ω hω p hp
  rw [hω p hp,neg_add,Real.exp_add,Laplace.psi]
  ring

end Unified.Theory09
