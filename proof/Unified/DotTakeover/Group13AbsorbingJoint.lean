import Unified.DotTakeover.Group13AbsorbingRestricted

/-! Joint spatial versions at positive deterministic times.
A single vanishing upper bound precedes the quantifiers over all starts,
filtrations, noises, retained sets, fields and versions. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Group13.Band Unified.Local17.Physical
open scoped NNReal ENNReal Unified.Conv
noncomputable section
namespace Group13.Absorbing

/- The initial field is measurable for F 0. The positive-time version
   is only jointly measurable for the ambient sigma algebra. -/
private theorem compact_at_initial {I : Set ℝ} {k γ : ℝ} {C : ℝ≥0∞} (hI : IsCompact I) (M : ℝ) (hC : C ≠ ∞)
    (hk : 0 < k) (hg : 0 ≤ γ) (hγ : γ < 1) :
    ∃ B > (0:ℝ), Tendsto (localRate I C B M k γ) (𝓝[>] 0) (𝓝 0) ∧
      ∀ {Ξ : Type*} [mΞ : MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
        (m₀ : MeasurableSpace Ξ), m₀ ≤ mΞ →
      ∀ (g : Ξ → ℝ → ℝ) (η : ℝ → Ξ → ℝ → ℝ),
        Measurable[m₀.prod (borel ℝ)] (Function.uncurry g) →
        (∀ᵐ w ∂P, Integrable (g w) ∧ 0 ≤ᵐ[volume] g w ∧ mass128 (g w) ≤ M) →
        (∀ t > 0, Measurable[mΞ.prod (borel ℝ)] (Function.uncurry (η t))) →
        (∀ t > 0, ∀ x, P⁻[fun w => ‖η t w x‖ₑ | m₀] ≤ᵐ[P]
          fun w => C * noiseProfile k γ t (heat t (g w) x)) →
        ∀ δ ∈ Ioc (0:ℝ) (1/2),
          (⨆ t ∈ Ioc (0:ℝ) δ, ∫⁻ w, (∫⁻ x in I, ‖η t w x‖ₑ) ∂P) ≤
            localRate I C B M k γ δ := by
  obtain ⟨B,hB,hb⟩ := Unified.Theory12.d_heat_local_mass hI
  refine ⟨B,hB,localRate_zero hI hC B M hk hγ,?_⟩
  intro Ξ mΞ P _ m₀ h₀ g η hm hp hη h δ hd
  apply iSup₂_le
  intro t ht
  have hm' : Measurable[mΞ.prod (borel ℝ)] (Function.uncurry g) :=
    hm.mono (MeasurableSpace.prod_mono h₀ le_rfl) le_rfl
  refine spatial_swap (m := mΞ) (P := P) (η := η t) (v := fun w x => heat t (g w) x)
    (hη t ht.1) (random_heat_meas (m := mΞ) hm' ht.1) hk hg hγ ht ?_ ?_
  · filter_upwards [hp] with w hw
    refine ⟨heat_int hw.1 ht.1.le, ae_of_all _ (heat_nonneg_start hw.2.1 ht.1), ?_⟩
    exact (hb _ hw.1 hw.2.1 t ⟨ht.1,ht.2.trans hd.2⟩).trans
      (mul_le_mul_of_nonneg_left hw.2.2 hB.le)
  · intro x
    rw [← lintegral_condLExp h₀ P (fun w => ‖η t w x‖ₑ)]
    exact lintegral_mono_ae (h t ht.1 x)

theorem compact_white {I : Set ℝ} (hI : IsCompact I) (m₁ : ℝ)
    {γ : ℝ} (hl : 1/2 ≤ γ) (hg' : γ < 1) :
    ∃ B > (0:ℝ), Tendsto (localRate I (whiteCost γ) B m₁ (powerIndex 2 γ) γ)
      (𝓝[>] 0) (𝓝 0) ∧
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (Z : WhiteNoise P F)
      {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
      (g : Ω → ℝ → ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
      (u : Paths.Field Ω) (η : ℝ → Ω → ℝ → ℝ)
      (hu : Paths.PredictableField F.predictable u),
      Measurable[(F 0).prod (borel ℝ)] (Function.uncurry g) →
      (∀ᵐ w ∂P, Integrable (g w) ∧ 0 ≤ᵐ[volume] g w ∧ mass128 (g w) ≤ m₁) →
      (∀ s w y, 0 ≤ c s w y) →
      (∀ T : ℝ≥0, 0 < T →
        (∀ᵐ w ∂P, (∫⁻ p, Clock.power u (2*γ) w p ∂Clock.spaceTime T) ≠ ∞) ∧
        ∃ (hf : ∀ᵐ w ∂P, clock 2 0 T (Conv.integrand T γ u) w ≠ ∞) (M : ℝ≥0 → Ω → Conv.Space),
          Walsh Z Conv.basis (Conv.integrand_pred hu T γ) hf M ∧
          (∀ᵐ w ∂P, AbsorbedAt T γ (g w) c u w (M T w))) →
      (∀ t > 0, Measurable (Function.uncurry (η t))) →
      (∀ t : ℝ, 0 < t → ∀ x, ∃ (hL : ∀ᵐ w ∂P, clock 2 0 t.toNNReal (pole t.toNNReal x γ u) w ≠ ∞)
        (L : ℝ≥0 → Ω → ℝ),
          Walsh Z b (pole_pred hu t.toNNReal x γ) hL L ∧
          (fun w => η t w x) =ᵐ[P] L t.toNNReal) →
      ∀ δ ∈ Ioc (0:ℝ) (1/2),
        (⨆ t ∈ Ioc (0:ℝ) δ, ∫⁻ w, (∫⁻ x in I, ‖η t w x‖ₑ) ∂P) ≤
          localRate I (whiteCost γ) B m₁ (powerIndex 2 γ) γ δ := by
  have hk := powerIndex_pos' (by norm_num : (1:ℝ) < 2) le_rfl hg'
  have hg := (exp_range (by norm_num : (1:ℝ) < 2) hl).1
  obtain ⟨B,hB,ht,hb⟩ := compact_at_initial hI m₁ (whiteCost_fin hl hg') hk hg hg'
  refine ⟨B,hB,ht,?_⟩
  intro Ω m P _ F _ _ Z ι _ b g c u η hu h0 hi hc hs hη hv
  refine hb P (F 0) (F.le 0) g η h0 hi hη ?_
  intro t ht₀ x
  have hT := Real.toNNReal_pos.mpr ht₀
  obtain ⟨hf,hf',M,j,h⟩ := hs _ hT
  obtain ⟨hL,L,jl,he⟩ := hv t ht₀ x
  obtain ⟨_,_,_,hall⟩ := absorbing_noise_white b hT x hu hl hg' h0
    (hi.mono fun _ hw => ⟨hw.1,hw.2.1⟩) hc hf j h
  have h₁ := hall L jl
  unfold poleBound at h₁
  rw [Real.coe_toNNReal _ ht₀.le] at h₁
  have e : (fun w => ‖η t w x‖ₑ) =ᵐ[P] (fun w => ‖L t.toNNReal w‖ₑ) :=
    he.mono fun w hw => congrArg (fun z : ℝ => ‖z‖ₑ) hw
  exact (condLExp_congr_ae (mΩ := F 0) e).le.trans h₁

theorem compact_jump {I : Set ℝ} (hI : IsCompact I) (m₁ : ℝ)
    {a : Index} {γ : ℝ} (hl : 1/a.val ≤ γ) (hg' : γ < 1) :
    ∃ B > (0:ℝ), Tendsto (localRate I (jumpCost a γ) B m₁ (powerIndex a.val γ) γ)
      (𝓝[>] 0) (𝓝 0) ∧
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (D : MarkedPRM a P F) (S : Set Point) (hS : MeasurableSet S)
      {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
      (g : Ω → ℝ → ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
      (u : Paths.Field Ω) (η : ℝ → Ω → ℝ → ℝ)
      (hu : Paths.PredictableField F.predictable u),
      Measurable[(F 0).prod (borel ℝ)] (Function.uncurry g) →
      (∀ᵐ w ∂P, Integrable (g w) ∧ 0 ≤ᵐ[volume] g w ∧ mass128 (g w) ≤ m₁) →
      (∀ s w y, 0 ≤ c s w y) →
      (∀ T : ℝ≥0, 0 < T →
        (∀ᵐ w ∂P, (∫⁻ p, Clock.power u (a.val*γ) w p ∂Clock.spaceTime T) ≠ ∞) ∧
        ∃ (M : ℝ≥0 → Ω → Conv.Space),
          Jump Conv.basis D (Conv.integrand T γ u) 0 T S M ∧
          (∀ᵐ w ∂P, AbsorbedAt T γ (g w) c u w (M T w))) →
      (∀ t > 0, Measurable (Function.uncurry (η t))) →
      (∀ t : ℝ, 0 < t → ∀ x, ∃ (L : ℝ≥0 → Ω → ℝ),
          Jump b D (pole t.toNNReal x γ u) 0 t.toNNReal S L ∧
          (fun w => η t w x) =ᵐ[P] L t.toNNReal) →
      ∀ δ ∈ Ioc (0:ℝ) (1/2),
        (⨆ t ∈ Ioc (0:ℝ) δ, ∫⁻ w, (∫⁻ x in I, ‖η t w x‖ₑ) ∂P) ≤
          localRate I (jumpCost a γ) B m₁ (powerIndex a.val γ) γ δ := by
  have hk := powerIndex_pos' a.property.1 a.property.2.le hg'
  have hg := (exp_range a.property.1 hl).1
  obtain ⟨B,hB,ht,hb⟩ := compact_at_initial hI m₁ (jumpCost_fin (a := a) hl hg') hk hg hg'
  refine ⟨B,hB,ht,?_⟩
  intro Ω m P _ F _ _ D S hS ι _ b g c u η hu h0 hi hc hs hη hv
  refine hb P (F 0) (F.le 0) g η h0 hi hη ?_
  intro t ht₀ x
  have hT := Real.toNNReal_pos.mpr ht₀
  obtain ⟨hf,M,j,h⟩ := hs _ hT
  obtain ⟨L,jl,he⟩ := hv t ht₀ x
  obtain ⟨_,_,_,hall⟩ := absorbing_noise_jump b hT x hu hl hg' h0
    (hi.mono fun _ hw => ⟨hw.1,hw.2.1⟩) hc hf hS j h
  have h₁ := hall L jl
  unfold poleBound at h₁
  rw [Real.coe_toNNReal _ ht₀.le] at h₁
  have e : (fun w => ‖η t w x‖ₑ) =ᵐ[P] (fun w => ‖L t.toNNReal w‖ₑ) :=
    he.mono fun w hw => congrArg (fun z : ℝ => ‖z‖ₑ) hw
  exact (condLExp_congr_ae (mΩ := F 0) e).le.trans h₁

theorem compact_restricted {I : Set ℝ} (hI : IsCompact I) (m₁ : ℝ)
    {a : Index} {γ : ℝ} (hl : 1/a.val ≤ γ) (hg' : γ < 1) :
    ∃ B > (0:ℝ), Tendsto (localRate I (jumpCost a γ) B m₁ (powerIndex a.val γ) γ)
      (𝓝[>] 0) (𝓝 0) ∧
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (S : Set Point) (R : Restricted a S P F)
      {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
      (g : Ω → ℝ → ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
      (u : Paths.Field Ω) (η : ℝ → Ω → ℝ → ℝ)
      (hu : Paths.PredictableField F.predictable u),
      Measurable[(F 0).prod (borel ℝ)] (Function.uncurry g) →
      (∀ᵐ w ∂P, Integrable (g w) ∧ 0 ≤ᵐ[volume] g w ∧ mass128 (g w) ≤ m₁) →
      (∀ s w y, 0 ≤ c s w y) →
      (∀ T : ℝ≥0, 0 < T →
        (∀ᵐ w ∂P, (∫⁻ p, Clock.power u (a.val*γ) w p ∂Clock.spaceTime T) ≠ ∞) ∧
        ∃ (M : ℝ≥0 → Ω → Conv.Space),
          R.IsJump Conv.basis (Conv.integrand T γ u) 0 T M ∧
          (∀ᵐ w ∂P, AbsorbedAt T γ (g w) c u w (M T w))) →
      (∀ t > 0, Measurable (Function.uncurry (η t))) →
      (∀ t : ℝ, 0 < t → ∀ x, ∃ (L : ℝ≥0 → Ω → ℝ),
          R.IsJump b (pole t.toNNReal x γ u) 0 t.toNNReal L ∧
          (fun w => η t w x) =ᵐ[P] L t.toNNReal) →
      ∀ δ ∈ Ioc (0:ℝ) (1/2),
        (⨆ t ∈ Ioc (0:ℝ) δ, ∫⁻ w, (∫⁻ x in I, ‖η t w x‖ₑ) ∂P) ≤
          localRate I (jumpCost a γ) B m₁ (powerIndex a.val γ) γ δ := by
  have hk := powerIndex_pos' a.property.1 a.property.2.le hg'
  have hg := (exp_range a.property.1 hl).1
  obtain ⟨B,hB,ht,hb⟩ := compact_at_initial hI m₁ (jumpCost_fin (a := a) hl hg') hk hg hg'
  refine ⟨B,hB,ht,?_⟩
  intro Ω m P _ F _ _ S R ι _ b g c u η hu h0 hi hc hs hη hv
  refine hb P (F 0) (F.le 0) g η h0 hi hη ?_
  intro t ht₀ x
  have hT := Real.toNNReal_pos.mpr ht₀
  obtain ⟨hf,M,j,h⟩ := hs _ hT
  obtain ⟨L,jl,he⟩ := hv t ht₀ x
  obtain ⟨_,_,_,hall⟩ := absorbing_noise_restricted b hT x hu hl hg' h0
    (hi.mono fun _ hw => ⟨hw.1,hw.2.1⟩) hc hf j h
  have h₁ := hall L jl
  unfold poleBound at h₁
  rw [Real.coe_toNNReal _ ht₀.le] at h₁
  have e : (fun w => ‖η t w x‖ₑ) =ᵐ[P] (fun w => ‖L t.toNNReal w‖ₑ) :=
    he.mono fun w hw => congrArg (fun z : ℝ => ‖z‖ₑ) hw
  exact (condLExp_congr_ae (mΩ := F 0) e).le.trans h₁

end Group13.Absorbing

#check Group13.Absorbing.compact_white
#check Group13.Absorbing.compact_jump
#check Group13.Absorbing.compact_restricted
#print axioms Group13.Absorbing.compact_white
#print axioms Group13.Absorbing.compact_jump
#print axioms Group13.Absorbing.compact_restricted
