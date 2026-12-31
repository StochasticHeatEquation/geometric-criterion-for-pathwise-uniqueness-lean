import CellIntegralDescent20
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable TopologicalSpace SHEUnified.G20Cells
open scoped NNReal ENNReal Topology Classical
namespace SHEUnified.G20Desc

variable {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
  {D : Finset ℤ} {P : Measure Ω} [IsProbabilityMeasure P] {R : Measure Ξ} [IsProbabilityMeasure R]
  {Z : Ω → Cells D} {W : Ξ → Cells D}

lemma right_ext {x y : Trace} (hx : IsRightContinuous x) (hy : IsRightContinuous y)
    (eq : ∀ n, x (denseSeq ℝ≥0 n) = y (denseSeq ℝ≥0 n)) : x = y := by
  funext t
  open Metric in
    have h (n : ℕ) : ∃ k, denseSeq ℝ≥0 k ∈ Ioi t ∩ ball t (radius n) :=
      (denseRange_denseSeq _).exists_mem_open (isOpen_Ioi.inter isOpen_ball)
        (Filter.nonempty_of_mem (f := 𝓝[>] t) (inter_mem_nhdsWithin _ (ball_mem_nhds _ (radius_pos n))))
  choose f hf using h
  have lim : Tendsto (denseSeq ℝ≥0 ∘ f) atTop (𝓝[≥] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_,
      Eventually.of_forall fun n => (show t < denseSeq ℝ≥0 (f n) from (hf n).1).le⟩
    intro ε hε
    filter_upwards [radius_zero.eventually (gt_mem_nhds hε)] with n hn
    exact (Metric.mem_ball.mp (hf n).2).trans hn
  exact tendsto_nhds_unique_of_eventuallyEq
    (((isRightContinuous_iff_continuousWithinAt_Ici.mp hx) t).tendsto.comp lim)
    (((isRightContinuous_iff_continuousWithinAt_Ici.mp hy) t).tendsto.comp lim)
    (Eventually.of_forall fun n => eq (f n))

lemma cell_meas (D : Finset ℤ) (i : ↥D) (t : ℝ≥0) :
    Measurable (fun w : Cells D => w i t) :=
  (measurable_pi_apply t).comp (measurable_pi_apply i)

section Borel
variable [StandardBorelSpace Ξ] [Nonempty Ξ]

def markKernel (R : Measure Ξ) [IsProbabilityMeasure R] (W : Ξ → Cells D)
    {Z : Ω → Cells D} (hz : Measurable Z) : Kernel Ω Ξ :=
  (condDistrib id W R).comap Z hz

instance markKernel_markov (hz : Measurable Z) : IsMarkovKernel (markKernel R W hz) := by
  unfold markKernel
  infer_instance

/-- Resample only the reference outcome conditionally on the given cell noise. -/
abbrev extend (P : Measure Ω) [IsProbabilityMeasure P] (R : Measure Ξ) [IsProbabilityMeasure R]
    (W : Ξ → Cells D) {Z : Ω → Cells D} (hz : Measurable Z) :=
  P ⊗ₘ markKernel R W hz

theorem coupled_joint (hz : Measurable Z) (hw : Measurable W)
    (hlaw : P.map Z = R.map W) :
    (extend P R W hz).map (fun p => (Z p.1,p.2)) = R.map (fun ξ => (W ξ,ξ)) := by
  have joint := compProd_map_condDistrib (μ := R) hw.aemeasurable measurable_id.aemeasurable
  change R.map W ⊗ₘ condDistrib id W R = R.map (fun ξ => (W ξ,ξ)) at joint
  rw [← joint,← hlaw]
  ext A hA
  have hf : Measurable (fun p : Ω × Ξ => (Z p.1,p.2)) :=
    (hz.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hf hA, Measure.compProd_apply (hf hA),Measure.compProd_apply hA,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hz]
  rfl

theorem coupled_snd (hz : Measurable Z) (hw : Measurable W)
    (hlaw : P.map Z = R.map W) : (extend P R W hz).map Prod.snd = R := by
  have h := congrArg (Measure.map (Prod.snd : Cells D × Ξ → Ξ)) (coupled_joint hz hw hlaw)
  have h1 : Measurable (fun p : Ω × Ξ => (Z p.1,p.2)) := (hz.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable (fun ξ => (W ξ,ξ)) := hw.prodMk measurable_id
  rw [Measure.map_map measurable_snd h1,Measure.map_map measurable_snd h2] at h
  exact h.trans Measure.map_id

theorem coupled_equal (hz : Measurable Z) (hw : Measurable W)
    (hlaw : P.map Z = R.map W)
    (cz : ∀ᵐ ω ∂P, ∀ i, IsRightContinuous (Z ω i))
    (cw : ∀ᵐ ξ ∂R, ∀ i, IsRightContinuous (W ξ i)) :
    ∀ᵐ p ∂extend P R W hz, Z p.1 = W p.2 := by
  let f : Ω × Ξ → Cells D × Ξ := fun p => (Z p.1,p.2)
  have hf : Measurable f := (hz.comp measurable_fst).prodMk measurable_snd
  have each (i : ↥D) (n : ℕ) : ∀ᵐ p ∂extend P R W hz,
      Z p.1 i (denseSeq ℝ≥0 n) = W p.2 i (denseSeq ℝ≥0 n) := by
    let t := denseSeq ℝ≥0 n
    have ma : MeasurableSet {p : Cells D × Ξ | p.1 i t = W p.2 i t} :=
      measurableSet_eq_fun ((cell_meas D i t).comp measurable_fst)
        ((cell_meas D i t).comp (hw.comp measurable_snd))
    apply ae_of_ae_map (p := fun p => p.1 i t = W p.2 i t) hf.aemeasurable
    unfold f
    have h2 : Measurable (fun ξ => (W ξ,ξ)) := hw.prodMk measurable_id
    rw [coupled_joint hz hw hlaw,ae_map_iff h2.aemeasurable ma]
    exact Eventually.of_forall fun ξ => rfl
  have hcw : ∀ᵐ p ∂extend P R W hz, ∀ i, IsRightContinuous (W p.2 i) := by
    apply ae_of_ae_map (p := fun ξ => ∀ i, IsRightContinuous (W ξ i)) measurable_snd.aemeasurable
    rwa [coupled_snd hz hw hlaw]
  have hcz := (ae_fst_iff P (markKernel R W hz) (fun ω => ∀ i, IsRightContinuous (Z ω i))).mpr cz
  filter_upwards [hcz,hcw,ae_all_iff.mpr fun i => ae_all_iff.mpr (each i)] with p hp hq he
  exact funext fun i => right_ext (hp i) (hq i) (he i)

end Borel

def splitCells (t : ℝ≥0) (z : Cells D) := (truncateCells z t,futureCells z t)
def glueCells (t : ℝ≥0) (p : Cells D × Cells D) : Cells D :=
  fun i r => if r ≤ t then p.1 i r else p.1 i t + p.2 i (r-t)

lemma split_meas (t : ℝ≥0) : Measurable (splitCells (D := D) t) :=
  (Measurable.of_eval fun i => Measurable.of_eval fun r => cell_meas D i (min t r)).prodMk
    (Measurable.of_eval fun i => Measurable.of_eval fun r =>
      (cell_meas D i (t+r)).sub (cell_meas D i t))

lemma glue_meas (t : ℝ≥0) : Measurable (glueCells (D := D) t) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro r
  by_cases h : r ≤ t
  · simp only [glueCells,ite_eq_left h]
    exact (cell_meas D i r).comp measurable_fst
  · simp only [glueCells,ite_eq_right h]
    exact ((cell_meas D i t).comp measurable_fst).add ((cell_meas D i (r-t)).comp measurable_snd)

lemma glue_split (t : ℝ≥0) : glueCells (D := D) t ∘ splitCells t = id := by
  funext w i r
  by_cases h : r ≤ t
  · simp [glueCells,splitCells,truncateCells,h]
  · simp [glueCells,splitCells,truncateCells,futureCells,increment,h,
      add_tsub_cancel_of_le (le_of_not_ge h)]

lemma push_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {f : A → B} {w : B → ℝ≥0∞} (hf : Measurable f) (hw : Measurable w) :
    (μ.withDensity (w ∘ f)).map f = (μ.map f).withDensity w := by
  ext T hT
  rw [Measure.map_apply hf hT,withDensity_apply _ (hf hT),withDensity_apply _ hT,
    setLIntegral_map hT hw hf]
  rfl

variable {F : Filtration ℝ≥0 mΩ} {H : Filtration ℝ≥0 mΞ}
def CellAdapted (F : Filtration ℝ≥0 mΩ) (Z : Ω → Cells D) :=
  ∀ i r, Measurable[F r] (fun ω => Z ω i r)

lemma CellAdapted.full (h : CellAdapted F Z) : Measurable Z :=
  Measurable.of_eval fun i => Measurable.of_eval fun r => (h i r).mono (F.le r) le_rfl

lemma CellAdapted.past (h : CellAdapted F Z) (t : ℝ≥0) :
    Measurable[F t] (fun ω => truncateCells (Z ω) t) := by
  let : MeasurableSpace Ω := F t
  exact Measurable.of_eval fun i => Measurable.of_eval fun r =>
    (h i (min t r)).mono (F.mono (min_le_left _ _)) le_rfl

theorem split_product (hz : CellAdapted F Z) (hi : independentFuture P F Z)
    {t : ℝ≥0} {A : Set Ω} (ha : MeasurableSet[F t] A) :
    ((P.restrict A).map Z).map (splitCells t) =
      ((P.restrict A).map (fun ω => truncateCells (Z ω) t)).prod (P.map (originalIncrements Z)) := by
  have m1 := (hz.past t).mono (F.le t) le_rfl
  have m2 : Measurable (originalIncrements Z) := ((split_meas 0).comp hz.full).snd
  symm
  apply Measure.prod_eq
  intro B C hb hc
  rw [Measure.map_map (split_meas t) hz.full,Measure.map_apply ((split_meas t).comp hz.full) (hb.prod hc),
    Measure.restrict_apply (((split_meas t).comp hz.full) (hb.prod hc)),
    Measure.map_apply m1 hb,Measure.restrict_apply (m1 hb),Measure.map_apply m2 hc]
  have hx := hi t _ (((hz.past t) hb).inter ha) C hc
  unfold originalIncrements
  rw [← hx]
  congr 1
  ext ω
  exact and_assoc.trans (and_congr_right fun _ => and_comm) |>.trans and_assoc.symm

/-- Conditioning on an arbitrary original past event changes the law of
the entire path by a density measurable with respect to the past alone. -/
theorem past_density (hz : CellAdapted F Z) (hi : independentFuture P F Z)
    {t : ℝ≥0} {A : Set Ω} (ha : MeasurableSet[F t] A) :
    ∃ w : Cells D → ℝ≥0∞, Measurable w ∧
      (P.restrict A).map Z = (P.map Z).withDensity (fun z => w (truncateCells z t)) := by
  let v := fun ω => truncateCells (Z ω) t
  let μ := P.map v
  let ν := (P.restrict A).map v
  have hv : Measurable v := (hz.past t).mono (F.le t) le_rfl
  have hac : ν ≪ μ := (show P.restrict A ≪ P from Measure.restrict_le_self.absolutelyContinuous).map hv
  let w := ν.rnDeriv μ
  have hw : Measurable w := Measure.measurable_rnDeriv _ _
  have hw' : Measurable (fun p : Cells D × Cells D => w p.1) := hw.comp measurable_fst
  refine ⟨w,hw,?_⟩
  have hu := split_product hz hi (t := t) (A := univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at hu
  have he : ((P.restrict A).map Z).map (splitCells t) =
      ((P.map Z).withDensity (fun z => w (truncateCells z t))).map (splitCells t) := by
    rw [split_product hz hi ha]
    change ν.prod _ = ((P.map Z).withDensity ((fun p : Cells D × Cells D => w p.1) ∘
      splitCells t)).map (splitCells t)
    rw [push_density _ (split_meas t) hw',hu,← prod_withDensity_left hw]
    exact congrArg (fun x : Measure (Cells D) => x.prod (P.map (originalIncrements Z)))
      (Measure.withDensity_rnDeriv_eq ν μ hac).symm
  have he' := congrArg (Measure.map (glueCells t)) he
  rwa [Measure.map_map (glue_meas t) (split_meas t),Measure.map_map (glue_meas t) (split_meas t),
    glue_split,Measure.map_id,Measure.map_id] at he'

section Weight
variable [StandardBorelSpace Ξ] [Nonempty Ξ]

theorem coupled_weight (hz : CellAdapted F Z) (hw : CellAdapted H W)
    (hlaw : P.map Z = R.map W) (hi : independentFuture P F Z)
    {t : ℝ≥0} {A : Set Ω} (ha : MeasurableSet[F t] A) :
    ∃ u : Ξ → ℝ≥0∞, Measurable[H t] u ∧
       ∀ B : Set Ξ, MeasurableSet B → extend P R W hz.full (A ×ˢ B) = ∫⁻ ξ in B, u ξ ∂R := by
  obtain ⟨w,mw,e⟩ := past_density hz hi ha
  let d := fun z => w (truncateCells z t)
  have md : Measurable d := mw.comp (split_meas t).fst
  refine ⟨d ∘ W,mw.comp (hw.past t),?_⟩
  intro B hB
  let κ := condDistrib id W R
  have mk : Measurable (fun z => κ z B) := κ.measurable_coe hB
  have mh : Measurable (fun p : Cells D × Ξ => d p.1) := md.comp measurable_fst
  have mj : Measurable (fun ξ => (W ξ,ξ)) := hw.full.prodMk measurable_id
  have j : P.map Z ⊗ₘ κ = R.map (fun ξ => (W ξ,ξ)) := by
    rw [hlaw]
    exact compProd_map_condDistrib hw.full.aemeasurable measurable_id.aemeasurable
  have mA : MeasurableSet A := F.le t A ha
  rw [Measure.compProd_apply_prod mA hB]
  change (∫⁻ ω, κ (Z ω) B ∂P.restrict A) = _
  rw [← lintegral_map mk hz.full,e,lintegral_withDensity_eq_lintegral_mul _ md mk]
  have hh := Measure.setLIntegral_compProd (μ := P.map Z) (κ := κ) mh MeasurableSet.univ hB
  rw [j,setLIntegral_map (MeasurableSet.univ.prod hB) mh mj,Measure.restrict_univ] at hh
  simp only [setLIntegral_const, Set.univ_prod,Set.preimage_preimage] at hh
  exact hh.symm

end Weight

omit [IsProbabilityMeasure R] in
lemma indep_weight {G J : MeasurableSpace Ξ} (hg : G ≤ mΞ) (hj : J ≤ mΞ)
    (hi : Indep G J R) {u : Ξ → ℝ≥0∞} (hu : Measurable[G] u)
    {B C : Set Ξ} (hb : MeasurableSet[G] B) (hc : MeasurableSet[J] C) :
    (∫⁻ ξ in B ∩ C, u ξ ∂R) = (∫⁻ ξ in B, u ξ ∂R) * R C := by
  have mb : Measurable[G] (B.indicator u) := hu.indicator hb
  have mc : Measurable[J] (C.indicator (fun _ => (1:ℝ≥0∞))) := by
    let : MeasurableSpace Ξ := J
    exact measurable_const.indicator hc
  have he := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (mb.mono hg le_rfl) (mc.mono hj le_rfl)
    (indep_of_indep_of_le hi mb.comap_le mc.comap_le)
  have eq : B.indicator u * C.indicator (fun _ => (1:ℝ≥0∞)) = (B ∩ C).indicator u := by
    ext ξ
    by_cases b : ξ ∈ B <;> by_cases c : ξ ∈ C <;> simp [b,c]
  rw [eq,lintegral_indicator ((hg _ hb).inter (hj _ hc)),lintegral_indicator (hg _ hb),
    lintegral_indicator (hj _ hc),setLIntegral_const,one_mul] at he
  exact he

def together (F : Filtration ℝ≥0 mΩ) (H : Filtration ℝ≥0 mΞ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × Ξ)) :=
  ⟨fun t => (F t).prod (H t),
   fun _ _ h => MeasurableSpace.prod_mono (F.mono h) (H.mono h),
   fun t => MeasurableSpace.prod_mono (F.le t) (H.le t)⟩

theorem coupled_indep [StandardBorelSpace Ξ] [Nonempty Ξ]
    (hz : CellAdapted F Z) (hw : CellAdapted H W)
    (hlaw : P.map Z = R.map W) (hi : independentFuture P F Z)
    {t : ℝ≥0} (𝒥 : ℝ≥0 → MeasurableSpace Ξ) (hj : 𝒥 t ≤ mΞ) (hind : Indep (H t) (𝒥 t) R) :
    Indep (together F H t) ((𝒥 t).comap Prod.snd) (extend P R W hz.full) := by
  have hj' : (𝒥 t).comap (Prod.snd : Ω × Ξ → Ξ) ≤ mΩ.prod mΞ :=
    (MeasurableSpace.comap_mono hj).trans measurable_snd.comap_le
  apply IndepSets.indep ((together F H).le t) hj'
    (@isPiSystem_prod Ω Ξ (F t) (H t)) (@MeasurableSpace.isPiSystem_measurableSet (Ω × Ξ) ((𝒥 t).comap Prod.snd))
    (@generateFrom_prod Ω Ξ (F t) (H t)).symm
    (@MeasurableSpace.generateFrom_measurableSet (Ω × Ξ) ((𝒥 t).comap Prod.snd)).symm
  rw [IndepSets_iff]
  rintro _ _ ⟨A,hA,B,hB,rfl⟩ ⟨C,hC,rfl⟩
  obtain ⟨u,hu,e⟩ := coupled_weight hz hw hlaw hi (t := t) (A := A) hA
  have hc := hj C hC
  have hb := H.le t B hB
  have hq : extend P R W hz.full (Prod.snd ⁻¹' C) = R C := by
    rw [← Measure.map_apply measurable_snd hc,coupled_snd hz.full hw.full hlaw]
  have hx : (A ×ˢ B) ∩ Prod.snd ⁻¹' C = A ×ˢ (B ∩ C) := by
    ext p
    exact and_assoc
  rw [hx,e _ (hb.inter hc),e _ hb,hq]
  exact indep_weight (H.le t) hj hind hu hB hC

variable {α : Unified.Stable.Index}

lemma future_counts_meas (M : MarkedPRM α R H) (t : ℝ≥0) :
    futureCounts M.count t ≤ mΞ := iSup_le fun A => (M.measurable A.val).comap_le

/-- Lift the entire marked random measure, including the full sigma-field
of future joint counts. Only the target law, past and future compatibility are needed. -/
def pullPRM (M : MarkedPRM α R H) {π : Ω → Ξ} (mp : Measurable π) (law : P.map π = R)
    (past : ∀ t, Measurable[F t,H t] π)
    (future : ∀ t, Indep (F t) ((futureCounts M.count t).comap π) P) :
    MarkedPRM α P F where
  N p := M.N (π p)
  eval B hB := (M.eval B hB).comp mp
  count A p := M.count A (π p)
  measurable A := (M.measurable A).comp mp
  version A := by
    apply ae_of_ae_map (p := fun ξ => M.N ξ A.carrier = (M.count A ξ : ℝ≥0∞)) mp.aemeasurable
    rw [law]
    exact M.version A
  law A := by
    change P.map (M.count A ∘ π) = _
    rw [← Measure.map_map (M.measurable A) mp,law,M.law]
  disjoint n A h := by
    have hx (i : Fin n) : P.map (fun p => M.count (A i) (π p)) = R.map (M.count (A i)) :=
      (Measure.map_map (M.measurable (A i)) mp).symm.trans (by rw [law])
    have hv : Measurable (fun ξ i => M.count (A i) ξ) :=
      Measurable.of_eval fun i => M.measurable (A i)
    apply (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => ((M.measurable (A i)).comp mp).aemeasurable)).mpr
    change P.map ((fun ξ i => M.count (A i) ξ) ∘ π) =
      Measure.pi (fun i => P.map (fun p => M.count (A i) (π p)))
    rw [← Measure.map_map hv mp,law]
    simp only [hx]
    exact (M.disjoint n A h).map_fun_eq_pi_map (fun i => (M.measurable (A i)).aemeasurable)
  past t A h := (M.past t A h).comp (past t)
  future t := by
    have hf := future t
    unfold futureCounts at *
    simp only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp] at hf
    exact hf

def markExtension [StandardBorelSpace Ξ] [Nonempty Ξ]
    (hz : CellAdapted F Z) (hw : CellAdapted H W)
    (hlaw : P.map Z = R.map W) (hi : independentFuture P F Z)
    (M : MarkedPRM α R H) : MarkedPRM α (extend P R W hz.full) (together F H) :=
  pullPRM M measurable_snd (coupled_snd hz.full hw.full hlaw)
    (fun t => @measurable_snd Ω Ξ (F t) (H t))
    (fun t => coupled_indep hz hw hlaw hi (futureCounts M.count) (future_counts_meas M t) (M.future t))

#check coupled_joint
#print axioms coupled_joint
#check coupled_snd
#print axioms coupled_snd
#check coupled_equal
#print axioms coupled_equal
#check split_product
#print axioms split_product
#check past_density
#print axioms past_density
#check coupled_weight
#print axioms coupled_weight
#check coupled_indep
#print axioms coupled_indep
#check pullPRM
#print axioms pullPRM
#check markExtension
#print axioms markExtension
end SHEUnified.G20Desc
end
