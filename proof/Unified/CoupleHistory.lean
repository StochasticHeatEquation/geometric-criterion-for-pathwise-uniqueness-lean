import Unified.CoupleProjection

/-! The information property extends from past cylinders to
the whole generated sigma field. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω Δ : Type*} {A B : MeasurableSpace Δ} {H N U : MeasurableSpace Ω} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {X Y : Δ → Ω}

omit d in
private theorem one_union {s : ℕ → Set Δ} (hd : Pairwise (Function.onFun Disjoint s)) :
    oneOn (⋃ i, s i) = fun z => ∑' i, oneOn (s i) z := by
  funext z
  by_cases hz : z ∈ ⋃ i, s i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [tsum_eq_single i,oneOn,oneOn,indicator_of_mem hz,indicator_of_mem hi]
    intro j hj
    exact indicator_of_notMem (fun h => Set.disjoint_left.mp (hd hj) h hi) _
  rw [oneOn,indicator_of_notMem hz]
  have hv (i : ℕ) : oneOn (s i) z = 0 := indicator_of_notMem (fun h => hz (mem_iUnion.mpr ⟨i,h⟩)) _
  simp [hv]

theorem visible_sup (hx : Measurable X) (ha : A ≤ d) (hb : B ≤ d)
    (h : ∀ S T, MeasurableSet[A] S → MeasurableSet[B] T → Visible Q X H (S ∩ T)) :
    ∀ S, MeasurableSet[A ⊔ B] S → Visible Q X H S := by
  have hl : A ⊔ B ≤ d := sup_le ha hb
  refine @MeasurableSpace.induction_on_inter Δ (A ⊔ B) (fun s _ => Visible Q X H s) _
    (rect_gen A B) (rect_pi A B) ?_ ?_ ?_ ?_
  · refine ⟨fun _ => 0,measurable_const,?_⟩
    simp [oneOn,Function.comp_def]
  · rintro _ ⟨S,T,hS,hT,rfl⟩
    exact h S T hS hT
  · rintro S hS ⟨g,hg,he⟩
    refine ⟨fun ω => 1 - g ω,measurable_const.sub hg,?_⟩
    change Q[Sᶜ.indicator (fun _ => (1:ℝ)) | m.comap X] =ᵐ[Q] _
    rw [indicator_compl]
    refine (condExp_sub (integrable_const 1) (int_oneOn (hl S hS)) _).trans ?_
    rw [condExp_const hx.comap_le]
    filter_upwards [he] with z hz using congrArg (fun x => 1 - x) hz
  · intro s hd hs ih
    choose g hg he using ih
    refine ⟨fun ω => ∑' i, g i ω,by let : MeasurableSpace Ω := H; exact Measurable.tsum hg,?_⟩
    have hm (i : ℕ) : MeasurableSet (s i) := hl _ (hs i)
    have hint : (∑' i, ∫⁻ z, ‖oneOn (s i) z‖ₑ ∂Q) ≠ ∞ := by
      have hh (i : ℕ) (z : Δ) : ‖oneOn (s i) z‖ₑ = (s i).indicator (1 : Δ → ℝ≥0∞) z := by
        by_cases hi : z ∈ s i <;> simp [oneOn,hi]
      simp_rw [hh,lintegral_indicator_one (hm _)]
      rw [← measure_iUnion hd hm]
      exact measure_ne_top _ _
    rw [one_union hd]
    refine (condExp_tsum (fun i => (int_oneOn (P:=Q) (hm i)).aestronglyMeasurable) hint).trans ?_
    filter_upwards [ae_all_iff.mpr he] with z hz using tsum_congr hz

@[instance_reducible] def history (X Y : Δ → Ω) (H : MeasurableSpace Ω) :=
  H.comap X ⊔ H.comap Y

theorem Joining.visible (j : Joining P N Q X Y)
    (hh : H ≤ m) (hu : U ≤ m) (hi : Indep H U P) (hc : N ≤ (H ⊓ N) ⊔ U)
    {S : Set Δ} (hs : MeasurableSet[history X Y H] S) : Visible Q X H S := by
  refine visible_sup j.left.measurable ((MeasurableSpace.comap_mono hh).trans j.left.measurable.comap_le)
    ((MeasurableSpace.comap_mono hh).trans j.right.measurable.comap_le) ?_ S hs
  rintro _ _ ⟨A,ha,rfl⟩ ⟨B,hb,rfl⟩
  exact j.visible_rect hh hu hi hc ha hb

end Unified.Couple
