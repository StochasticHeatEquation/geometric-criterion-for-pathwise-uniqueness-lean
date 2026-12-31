import L13Split14

/- L07, Gaussian comparison split 2.  The only external step needed is
   Bridge.RandomStep for the very same a and W. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv AnyRank.Stability
namespace OrderChain.StabilityB.Bridge
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open OrderChain.Rank (H)
open OrderChain.Smooth (Frame)
open OrderChain.Coordinate (inc slab window_ext)
open AnyRank.Caps.Channel (onWhite spatialProfile)
open AnyRank.Refinement (Sample Time input_evaluate)
set_option maxHeartbeats 1600000

namespace TestGraph

/-- A finite family has an a.e. convergent common subsequence. Use this
    first in time, and inside that full set again in the sample variable. -/
lemma subseq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {k : ℕ}
    {u : ℕ → Fin k → Lp E 2 μ} {v : Fin k → Lp E 2 μ}
    (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i))) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      ∀ᵐ x ∂μ, ∀ i, Tendsto (fun n => u (a n) i x) atTop (𝓝 (v i x)) := by
  have part (s : Finset (Fin k)) : ∃ a : ℕ → ℕ, StrictMono a ∧
      ∀ᵐ x ∂μ, ∀ i ∈ s, Tendsto (fun n => u (a n) i x) atTop (𝓝 (v i x)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,ae_of_all _ fun _ i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i s _ ih =>
      obtain ⟨a,ha,hae⟩ := ih
      have ht : Tendsto (fun n => u (a n) i) atTop (𝓝 (v i)) :=
        (hu i).comp ha.tendsto_atTop
      obtain ⟨b,hb,hbe⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
      refine ⟨a ∘ b,ha.comp hb,?_⟩
      filter_upwards [hae,hbe] with x hx hy j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hy
      exact (hx j hj).comp hb.tendsto_atTop
  obtain ⟨a,ha,he⟩ := part Finset.univ
  exact ⟨a,ha,he.mono fun _ h i => h i (Finset.mem_univ _)⟩

lemma readSum {α : Type*} [MeasurableSpace α] {μ : Measure α} {k : ℕ}
    (N : ℕ) (z : ℕ → Fin k → Lp ℝ 2 μ) (f : ℕ → Fin k → α → ℝ)
    (hz : ∀ j i, ⇑(z j i) =ᵐ[μ] f j i) :
    ⇑(∑ j ∈ Finset.range N, ∑ i, z j i) =ᵐ[μ]
      fun x => ∑ j ∈ Finset.range N, ∑ i, f j i x := by
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr fun j => Lp.coeFn_fun_finsetSum Finset.univ (z j),
    ae_all_iff.mpr fun j => ae_all_iff.mpr (hz j)] with x hx hy
  apply Finset.sum_congr rfl
  intro j _
  erw [hx j]
  exact Finset.sum_congr rfl fun i _ => hy j i

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {a : Frame} {t : ℝ≥0}

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

/-- Read one coefficient of a common partition, allowing repeated nodes. -/
lemma row (d : Sample (spatialProfile a) P F 0 t) (h : H) (i : Fin a.width) :
    ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, ∀ y : ℝ,
      ⟪h,AnyRank.Refinement.input d i r ω⟫ * a.e i y = ∑ j ∈ Finset.range d.N,
        ⟪h,d.b j i ω⟫ * zeroExtendField (slab a i (d.time j) (d.time (j+1))) (r,ω,y) := by
  filter_upwards [input_evaluate d i] with r hr
  let v (j : ℕ) := (Ioc (d.time j:ℝ) (d.time (j+1):ℝ)).indicator
    (fun _ => (d.mem j i).toLp _) r
  rw [hr]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range d.N) v,
    ae_all_iff.mpr fun j => (d.mem j i).coeFn_toLp,Lp.coeFn_zero H 2 P] with ω hw hv hz y
  change ⟪h,(∑ j ∈ Finset.range d.N, v j) ω⟫ * a.e i y = _
  rw [hw,inner_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [slab,window_ext]
  by_cases hr' : r ∈ Ioc (d.time j:ℝ) (d.time (j+1):ℝ)
  · simp only [v,indicator_of_mem hr',hv j,ite_eq_left hr']
  simp only [v,indicator_of_notMem hr',hz,Pi.zero_apply,inner_zero_right,
    zero_mul,ite_eq_right hr',mul_zero]

variable {W : WhiteNoise P F}

/-- Finite simultaneous sum in the graph of closureIntegral W. -/
lemma grid (hs : RandomStep a W) (d : Sample (spatialProfile a) P F 0 t) (h : H) :
    ∃ z : (elementarySubspace P F).topologicalClosure,
      (∀ᵐ r ∂volume, ∀ᵐ ω ∂P, ∀ᵐ y ∂volume,
        z.val (r,ω,y) = ∑ i : Fin a.width, ⟪h,AnyRank.Refinement.input d i r ω⟫ * a.e i y) ∧
      closureIntegral W z = (innerSL ℝ h).compLpL 2 P (AnyRank.Refinement.value d (onWhite a W)) := by
  choose z hz hout using fun (j : ℕ) (i : Fin a.width) =>
    hs i (d.time j) (d.time (j+1)) (AnyRank.Refinement.step d j) (fun ω => ⟪h,d.b j i ω⟫)
      ((innerSL ℝ h).continuous.measurable.comp (d.adapted j i))
      ((d.mem j i).const_inner (𝕜:=ℝ) h)
  let Z := ∑ j ∈ Finset.range d.N, ∑ i, z j i
  refine ⟨Z,?_,?_⟩
  · have he : Z.val = ∑ j ∈ Finset.range d.N, ∑ i, (z j i).val := by
      simp only [Z,Submodule.coe_sum]
    rw [he]
    have hsum := readSum d.N (fun j i => (z j i).val)
      (fun j i p => ⟪h,d.b j i p.2.1⟫ *
        zeroExtendField (slab a i (d.time j) (d.time (j+1))) p) hz
    filter_upwards [Measure.ae_ae_of_ae_prod hsum,
      ae_all_iff.mpr (row d h)] with r hr hr'
    filter_upwards [Measure.ae_ae_of_ae_prod hr,
      ae_all_iff.mpr hr'] with ω hw hw'
    filter_upwards [hw] with y hy
    rw [hy,Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (hw' i y).symm
  · have he : closureIntegral W Z = ∑ j ∈ Finset.range d.N,
        ∑ i, closureIntegral W (z j i) := by
      simp only [Z,map_sum]
    rw [he]
    apply Lp.ext
    refine (readSum d.N (fun j i => closureIntegral W (z j i))
      (fun j i ω => ⟪h,d.b j i ω⟫ * inc a W i (d.time j) (d.time (j+1)) ω) hout).trans ?_
    filter_upwards [AnyRank.Refinement.read d (onWhite a W),
      (innerSL ℝ h).coeFn_compLp (AnyRank.Refinement.value d (onWhite a W))] with ω hx hy
    change _ = (innerSL ℝ h).compLp (AnyRank.Refinement.value d (onWhite a W)) ω
    rw [hy,hx]
    simp only [innerSL_apply_apply,inner_sum,real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _

omit [F.IsComplete P] [F.IsRightContinuous] in
/-- The Walsh isometry is a closed embedding. Thus convergence of the
    projected outputs already gives convergence of their preimages in
    product L². In particular there is no separate convergence premise. -/
lemma liftLimit (W : WhiteNoise P F)
    (z : ℕ → (elementarySubspace P F).topologicalClosure) {Y : Lp ℝ 2 P}
    (hy : Tendsto (fun n => closureIntegral W (z n)) atTop (𝓝 Y)) :
    ∃ x : (elementarySubspace P F).topologicalClosure,
      Tendsto (fun n => (z n).val) atTop (𝓝 x.val) ∧ closureIntegral W x = Y := by
  let S := (elementarySubspace P F).topologicalClosure
  have hc : IsClosed (S : Set (SheTheorem.FieldL2 P)) :=
    (elementarySubspace P F).isClosed_topologicalClosure
  let _ : CompleteSpace S := @IsClosed.completeSpace_coe (SheTheorem.FieldL2 P) _ _ (S : Set (SheTheorem.FieldL2 P)) hc
  have hi := (closureIntegral W).isometry
  have hm : Y ∈ Set.range (closureIntegral W) :=
    hi.isClosedEmbedding.isClosed_range.mem_of_tendsto hy
      (Eventually.of_forall fun n => ⟨z n,rfl⟩)
  obtain ⟨x,hx⟩ := hm
  have hl : Tendsto z atTop (𝓝 x) := by
    apply hi.isEmbedding.tendsto_nhds_iff.mpr
    rw [hx]
    exact hy
  exact ⟨x,(continuous_subtypeVal.tendsto x).comp hl,hx⟩

/-- Identify the product-L² limit of the inputs. Only the product
    representative on the left is disintegrated. On the right all null
    sets are nested, and the second refinement can depend on r. -/
lemma identify (a : Frame) (h : H)
    {z : ℕ → SheTheorem.FieldL2 P} {x : SheTheorem.FieldL2 P}
    {u : ℕ → Fin a.width → Time P} {c : Fin a.width → Time P}
    (hz : Tendsto z atTop (𝓝 x))
    (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (c i)))
    (he : ∀ n, ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, ∀ᵐ y ∂volume,
      z n (r,ω,y) = ∑ i, ⟪h,u n i r ω⟫ * a.e i y) :
    ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, ∀ᵐ y ∂volume,
      x (r,ω,y) = ∑ i, ⟪h,c i r ω⟫ * a.e i y := by
  obtain ⟨b,hb,hz'⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae
  obtain ⟨d,hd,hd'⟩ := subseq (u:=fun n => u (b n)) (v:=c)
    (fun i => (hu i).comp hb.tendsto_atTop)
  filter_upwards [Measure.ae_ae_of_ae_prod hz',hd',ae_all_iff.mpr he] with r hr hdr her
  obtain ⟨f,hf,hf'⟩ := subseq (u:=fun n i => u (b (d n)) i r) (v:=fun i => c i r) hdr
  filter_upwards [Measure.ae_ae_of_ae_prod hr,hf',ae_all_iff.mpr her] with ω hw hfw hew
  filter_upwards [hw,ae_all_iff.mpr hew] with y hy hey
  have left : Tendsto (fun n => z (b (d (f n))) (r,ω,y)) atTop (𝓝 (x (r,ω,y))) :=
    (hy.comp hd.tendsto_atTop).comp hf.tendsto_atTop
  have right : Tendsto (fun n => ∑ i, ⟪h,u (b (d (f n))) i r ω⟫ * a.e i y)
      atTop (𝓝 (∑ i, ⟪h,c i r ω⟫ * a.e i y)) :=
    tendsto_finsetSum _ fun i _ =>
      (tendsto_const_nhds.inner (𝕜:=ℝ) (hfw i)).mul tendsto_const_nhds
  exact tendsto_nhds_unique (left.congr' (Eventually.of_forall fun n => hey (b (d (f n))))) right

end TestGraph

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

/-- The finite-coordinate graph on the original noise, tested against
    any h in H. The same approximating partitions are used on both sides. -/
theorem graphRead (a : Frame) (W : WhiteNoise P F) (h : RandomStep a W) : GraphRead a W := by
  intro t c Y hY w
  obtain ⟨d,hi,hv⟩ := hY.approx
  choose z hz hout using fun n => TestGraph.grid h (d n) w
  let S := innerSL ℝ w
  let V := hY.mem.toLp _
  have hl : Tendsto (fun n => closureIntegral W (z n)) atTop (𝓝 (S.compLpL 2 P V)) := by
    simp_rw [hout]
    exact ((S.compLpL 2 P).continuous.tendsto V).comp hv
  obtain ⟨x,hx,ho⟩ := TestGraph.liftLimit W z hl
  refine ⟨x,TestGraph.identify a w (z:=fun n => (z n).val) (u:=fun n => AnyRank.Refinement.input (d n))
    hx hi hz,?_⟩
  rw [ho]
  filter_upwards [S.coeFn_compLp V,hY.mem.coeFn_toLp] with ω hw hy
  change S.compLp V ω = ⟪w,Y ω⟫
  rw [hw]
  change ⟪w,hY.mem.toLp _ ω⟫ = _
  rw [hy]

end OrderChain.StabilityB.Bridge

#print axioms OrderChain.StabilityB.Bridge.TestGraph.subseq
#print axioms OrderChain.StabilityB.Bridge.TestGraph.readSum
#print axioms OrderChain.StabilityB.Bridge.TestGraph.row
#print axioms OrderChain.StabilityB.Bridge.TestGraph.grid
#print axioms OrderChain.StabilityB.Bridge.TestGraph.liftLimit
#print axioms OrderChain.StabilityB.Bridge.TestGraph.identify
#check @OrderChain.StabilityB.Bridge.graphRead
#print axioms OrderChain.StabilityB.Bridge.graphRead
