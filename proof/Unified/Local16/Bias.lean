import Unified.Local16.Law

/-! First passage estimate under a nonnegative likelihood. We work directly
on finite deterministic grids and then pass to a countable dense set. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Bias

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ} {s t T : ℝ≥0}
  {B : Set Ω} {r : ℝ}

def law (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :=
  P.withDensity (fun ω => ENNReal.ofReal (Z t ω))

theorem event (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hst : s ≤ t) (hB : MeasurableSet[F s] B) :
    law P Z t B = ENNReal.ofReal (∫ ω in B, Z s ω ∂P) := by
  rw [law,withDensity_apply _ (F.le s _ hB),hm.setIntegral_eq hst hB,
    ofReal_integral_eq_lintegral_ofReal (hm.integrable t).integrableOn
      (ae_restrict_of_ae (hn.mono fun _ h => h t))]

theorem original (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1) (T : ℝ≥0) (hB : MeasurableSet[F 0] B) :
    law P Z T B = P B := by
  rw [event hm hn (show 0 ≤ T from bot_le) hB, setIntegral_congr_ae (F.le _ _ hB)
    (g := fun _ => (1:ℝ)) (h0.mono fun _ h _ => h),setIntegral_const,smul_eq_mul,
    mul_one,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem probability (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1) (T : ℝ≥0) : IsProbabilityMeasure (law P Z T) :=
  ⟨(original hm hn h0 T MeasurableSet.univ).trans measure_univ⟩

def grid (Z : ℝ≥0 → Ω → ℝ) (B : Set Ω) (s : ℝ≥0) (r : ℝ) (S : Finset ℝ≥0) :=
  B ∩ ⋃ u ∈ S, {ω | Z u ω < r * Z s ω}

theorem grid_bound (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hB : MeasurableSet[F s] B) (hr : 0 ≤ r) (S : Finset ℝ≥0)
    (hS : ∀ t ∈ S, t ∈ Icc s T) :
    law P Z T (grid Z B s r S) ≤ ENNReal.ofReal r * law P Z s (grid Z B s r S) := by
  induction S using Finset.induction_on_max with
  | empty => simp [grid]
  | insert t S hlt ih =>
    have ht := hS t (Finset.mem_insert_self ..)
    have hs : ∀ u ∈ S, u ∈ Icc s T := fun u h => hS _ (Finset.mem_insert_of_mem h)
    let E := grid Z B s r S
    let A := (B ∩ {ω | Z t ω < r * Z s ω}) \ E
    have hb := F.mono ht.1 _ hB
    have hz : Measurable[F t] (fun ω => r * Z s ω) :=
      measurable_const.mul ((hm.1 s).measurable.mono (F.mono ht.1) le_rfl)
    have he : MeasurableSet[F t] E := by
      exact hb.inter (S.measurableSet_biUnion fun u hu =>
        measurableSet_lt ((hm.1 u).measurable.mono (F.mono (hlt u hu).le) le_rfl) hz)
    have ha : MeasurableSet[F t] A :=
      MeasurableSet.diff (hb.inter (measurableSet_lt (hm.1 t).measurable hz)) he
    have hd : Disjoint E A := disjoint_left.mpr fun _ h h' => h'.2 h
    have hsplit : grid Z B s r (insert t S) = E ∪ A := by
      ext ω
      simp only [grid,A,E,mem_inter_iff,mem_iUnion,Finset.mem_insert,mem_union,Set.mem_sdiff]
      grind
    have hnew : law P Z T A ≤ ENNReal.ofReal r * law P Z s A := by
      rw [event hm hn ht.2 ha, law, withDensity_apply _ (F.le t _ ha),
        ← ofReal_integral_eq_lintegral_ofReal (hm.integrable s).integrableOn
          (ae_restrict_of_ae (hn.mono fun _ h => h s)), ← ENNReal.ofReal_mul hr,
        ← integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (setIntegral_mono_on (hm.integrable t).integrableOn
        ((hm.integrable s).const_mul r).integrableOn (F.le t _ ha)
        (fun ω h => (show Z t ω < r * Z s ω from h.1.2).le))
    rw [hsplit,measure_union hd (F.le t _ ha),measure_union hd (F.le t _ ha),mul_add]
    exact add_le_add (ih hs) hnew

theorem passage (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun u => Z u ω) (𝓝[>] t) (𝓝 (Z t ω)))
    (hst : s ≤ T) (hB : MeasurableSet[F s] B) (hr : 0 ≤ r) :
    law P Z T (B ∩ {ω | ∃ t ∈ Icc s T, Z t ω < r * Z s ω}) ≤
      ENNReal.ofReal r * law P Z T B := by
  classical
  obtain ⟨S,hs,hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let U := insert T (S ∩ Icc s T)
  have hu : U.Countable := (hs.mono inter_subset_left).insert T
  let : Countable U := hu.to_subtype
  let E := fun I : Finset U => grid Z B s r (I.image Subtype.val)
  have he : Monotone E := by
    intro I J hij
    exact inter_subset_inter_right _ (iUnion₂_mono' fun u h =>
      ⟨u,Finset.image_mono _ hij h,Subset.rfl⟩)
  have hsub : (B ∩ {ω | ∃ t ∈ Icc s T, Z t ω < r * Z s ω}) ≤ᵐ[law P Z T] ⋃ I, E I := by
    have hac : law P Z T ≪ P := withDensity_absolutelyContinuous _ _
    filter_upwards [hc.filter_mono hac.ae_le] with ω hw
    rintro ⟨hb,t,ht,h⟩
    obtain ⟨u,hu,hz⟩ : ∃ u ∈ U, Z u ω < r * Z s ω := by
      rcases ht.2.eq_or_lt with hEq | hlt
      · exact ⟨T,mem_insert ..,hEq ▸ h⟩
      obtain ⟨d,hd',he'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        ((hw t).eventually (gt_mem_nhds h))
      obtain ⟨v,hv,hv₁,hv₂⟩ := hd.exists_between (lt_min hd' hlt)
      exact ⟨v,Or.inr ⟨hv,ht.1.trans hv₁.le,(lt_min_iff.mp hv₂).2.le⟩,
        he' ⟨hv₁,(lt_min_iff.mp hv₂).1⟩⟩
    refine mem_iUnion.mpr ⟨{⟨u,hu⟩},hb,mem_iUnion₂.mpr ⟨u,?_,hz⟩⟩
    exact Finset.mem_image.mpr ⟨⟨u,hu⟩,Finset.mem_singleton_self _,rfl⟩
  refine (measure_mono_ae hsub).trans ?_
  rw [he.measure_iUnion,event hm hn hst hB,← event hm hn le_rfl hB]
  refine iSup_le fun I => (grid_bound hm hn hB hr (I.image Subtype.val) ?_).trans
    (mul_le_mul_right (measure_mono inter_subset_left) _)
  intro t ht
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
  rcases (show u.val = T ∨ u.val ∈ S ∩ Icc s T from u.property) with h|h
  · rw [show u.val = T from h]
    exact right_mem_Icc.mpr hst
  · exact h.2

theorem positive (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun u => Z u ω))
    (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1) (T : ℝ≥0) :
    ∀ᵐ ω ∂law P Z T, ∃ b : ℝ, 0 < b ∧ ∀ t ≤ T,
      b ≤ Z t ω ∧ b ≤ Function.leftLim (fun u => Z u ω) t := by
  have hac : law P Z T ≪ P := withDensity_absolutelyContinuous _ _
  let Q := law P Z T
  let : IsProbabilityMeasure Q := probability hm hn h0 T
  have he : ∀ᵐ ω ∂Q, ∃ b : ℝ, 0 < b ∧ ∀ t ≤ T, b ≤ Z t ω := by
    rw [ae_iff]
    apply le_antisymm _ bot_le
    have hv : Tendsto (fun r : ℝ => ENNReal.ofReal r) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)
        from tendsto_id.mono_left nhdsWithin_le_nhds)
    apply ge_of_tendsto hv
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h := passage hm hn (hc.mono fun _ hw => hw.isRightContinuous)
      (show (0:ℝ≥0) ≤ T from bot_le) MeasurableSet.univ (le_of_lt hr)
    change Q _ ≤ _ * Q univ at h
    rw [measure_univ,mul_one] at h
    refine (measure_mono_ae ?_).trans h
    filter_upwards [h0.filter_mono hac.ae_le] with ω hw
    intro hbad
    refine ⟨mem_univ _,?_⟩
    change ∃ t ∈ Icc 0 T, Z t ω < r * Z 0 ω
    by_contra! hgood
    exact hbad ⟨r,hr,fun t ht => by simpa [hw] using hgood t ⟨bot_le,ht⟩⟩
  filter_upwards [he,hc.filter_mono hac.ae_le] with ω hw hcad
  obtain ⟨b,hb,h⟩ := hw
  refine ⟨b,hb,fun t ht => ⟨h t ht,?_⟩⟩
  rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with rfl | hpos
  · rw [leftLim_eq_of_isBot (show IsBot (0:ℝ≥0) from isBot_bot)]
    exact h _ ht
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hpos⟩
  exact ge_of_tendsto (hcad.tendsto_nhdsLT_leftLim t)
    (mem_of_superset (self_mem_nhdsWithin (s := Iio t)) fun u hu => h u ((show u < t from hu).le.trans ht))

end Unified.Local16.Bias
