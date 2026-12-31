import DS5Freeze
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Jointly Borel observables whose sections are adapted remain adapted
    under substitution of an arbitrary known start independent of the
    future noise. No simultaneous exceptional set over all starts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped NNReal ENNReal symmDiff
namespace DS5.Diagonal
set_option maxHeartbeats 430000

variable {X E Ω : Type*} [MeasurableSpace X] [MeasurableSpace E] [CountablyGenerated E]
  [m : MeasurableSpace Ω] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {A : Set (X × E)} [Nonempty X]

theorem net (ha : MeasurableSet A) {ε : ℝ} (he : 0 < ε) :
    ∃ (u : ℕ → X) (j : X → ℕ), Measurable j ∧
      ∀ x, ρ ((Prod.mk x ⁻¹' A) ∆ (Prod.mk (u (j x)) ⁻¹' A)) ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨D,hD,hd⟩ := exists_countable_measureDense ρ
  obtain ⟨d,hd'⟩ := hD.exists_eq_range hd.nonempty
  have md (n : ℕ) : MeasurableSet (d n) := hd.measurable _ (by rw [hd']; exact mem_range_self _)
  let p := fun x n => ρ ((Prod.mk x ⁻¹' A) ∆ d n) < ENNReal.ofReal (ε/2)
  have hex (x : X) : ∃ n, p x n := by
    obtain ⟨s,hs,h⟩ := hd.approx _ (measurable_prodMk_left ha (x:=x))
      (measure_ne_top ρ _) _ (half_pos he)
    rw [hd'] at hs
    obtain ⟨n,rfl⟩ := hs
    exact ⟨n,h⟩
  let j := fun x => Nat.find (hex x)
  have mj : Measurable j := by
    apply measurable_find
    intro n
    have h : Measurable (fun x : X => ρ (Prod.mk x ⁻¹' (A ∆ (Prod.snd ⁻¹' d n)))) :=
      measurable_measure_prodMk_left (ha.symmDiff (measurable_snd (md n)))
    exact measurableSet_lt h measurable_const
  have hsel (n : ℕ) : ∃ y : X, (∃ x, p x n) → p y n := by
    by_cases h : ∃ x, p x n
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨Classical.arbitrary X,fun h' => (h h').elim⟩
  choose u hu using hsel
  refine ⟨u,j,mj,fun x => ?_⟩
  have a : p x (j x) := Nat.find_spec (hex x)
  have b := hu _ ⟨x,a⟩
  have c : ρ (d (j x) ∆ (Prod.mk (u (j x)) ⁻¹' A)) < ENNReal.ofReal (ε/2) := by
    rw [symmDiff_comm]
    exact b
  refine (measure_symmDiff_le _ (d (j x)) _).trans ?_
  exact (add_le_add a.le c.le).trans_eq (by
    rw [← ENNReal.ofReal_add (half_pos he).le (half_pos he).le,add_halves])

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
  {Z : Ω → E} {g : Ω → X} {t : ℝ≥0}

theorem approx (mg : Measurable[F 0] g) (mz : Measurable Z)
    (hi : Indep (F 0) (MeasurableSpace.comap Z inferInstance) P)
    (ha : MeasurableSet A) (hfix : ∀ x, MeasurableSet[F t] {ω | (x,Z ω) ∈ A})
    {ε : ℝ} (he : 0 < ε) :
    ∃ B, MeasurableSet[F t] B ∧ P ({ω | (g ω,Z ω) ∈ A} ∆ B) ≤ ENNReal.ofReal ε := by
  classical
  have mg' := mg.mono (F.le 0) le_rfl
  have hind : IndepFun g Z P := indep_of_indep_of_le hi mg.comap_le le_rfl
  have hp := hind.map_prod_eq_prod_map_map mg'.aemeasurable mz.aemeasurable
  let : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply mz MeasurableSet.univ,preimage_univ,measure_univ]⟩
  let : IsProbabilityMeasure (P.map g) :=
    ⟨by rw [Measure.map_apply mg' MeasurableSet.univ,preimage_univ,measure_univ]⟩
  obtain ⟨u,j,mj,hj⟩ := net (ρ:=P.map Z) ha he
  let C := (fun p : X × E => (u (j p.1),p.2)) ⁻¹' A
  have mc : MeasurableSet C := (((measurable_of_countable u).comp
    (mj.comp measurable_fst)).prodMk measurable_snd) ha
  let B := (fun ω => (g ω,Z ω)) ⁻¹' C
  have me : B = ⋃ n, {ω | j (g ω) = n} ∩ {ω | (u n,Z ω) ∈ A} := by
    ext ω
    simp only [B,C,mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨n,rfl,h⟩; exact h⟩
  have mb : MeasurableSet[F t] B := by
    rw [me]
    have mg0 := mg.mono (F.mono (show 0 ≤ t from bot_le)) le_rfl
    exact MeasurableSet.iUnion fun n =>
      (measurableSet_eq_fun (mj.comp mg0) measurable_const).inter (hfix _)
  refine ⟨B,mb,?_⟩
  change P ((fun ω => (g ω,Z ω)) ⁻¹' (A ∆ C)) ≤ _
  rw [← Measure.map_apply (mg'.prodMk mz) (ha.symmDiff mc),hp,
    Measure.prod_apply (ha.symmDiff mc)]
  refine (lintegral_mono (g:=fun _ => ENNReal.ofReal ε) hj).trans ?_
  rw [lintegral_const,measure_univ,mul_one]

theorem diagonal_set [F.IsComplete P] (mg : Measurable[F 0] g) (mz : Measurable Z)
    (hi : Indep (F 0) (MeasurableSpace.comap Z inferInstance) P)
    (ha : MeasurableSet A) (hfix : ∀ x, MeasurableSet[F t] {ω | (x,Z ω) ∈ A}) :
    MeasurableSet[F t] {ω | (g ω,Z ω) ∈ A} := by
  classical
  let S := {ω | (g ω,Z ω) ∈ A}
  choose B mb hb using fun n : ℕ => approx mg mz hi ha hfix (ε:=(1/2:ℝ)^n) (by positivity)
  have hsum : (∑' n, P (S ∆ B n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hb)
    have hs := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  let L := ⋃ i : ℕ, ⋂ n ≥ i, B n
  have ml : MeasurableSet[F t] L := MeasurableSet.iUnion fun i =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => mb n
  have e : L =ᵐ[P] S := by
    filter_upwards [ae_eventually_notMem hsum] with ω hw
    obtain ⟨N,hN⟩ := eventually_atTop.mp hw
    change ω ∈ L ↔ ω ∈ S
    simp only [L,mem_iUnion,mem_iInter]
    constructor
    · rintro ⟨i,h⟩
      by_contra hn
      exact hN (max N i) (le_max_left _ _) (Or.inr ⟨h _ (le_max_right _ _),hn⟩)
    · intro h
      exact ⟨N,fun n hn => by_contra fun he => hN n hn (Or.inl ⟨h,he⟩)⟩
  exact Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) ml e.symm

#print axioms net
#print axioms approx
#print axioms diagonal_set
end DS5.Diagonal
