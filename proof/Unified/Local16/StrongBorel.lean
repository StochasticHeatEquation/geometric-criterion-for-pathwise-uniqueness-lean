import Unified.Local16.StrongState
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal ENNReal Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
namespace Stamp

/-- A countable presentation of the evaluation sigma-algebra on càdlàg paths.
A small triple oscillation forces both one-sided limits, including at
times outside the chosen countable set. The second clause enforces the
correct values at the sampled times. -/
abbrev q := denseSeq ℝ≥0
def eps (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)
theorem eps_pos (k : ℕ) : 0 < eps k := by unfold eps; positivity
theorem small {e : ℝ} (he : 0 < e) : ∃ k, eps k < e :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)).exists

variable {E : Type*} [MetricSpace E]
def Good (z : ℕ → E) : Prop :=
  (∀ m k : ℕ, ∃ n : ℕ, ∀ i j l,
    q i < q j ∧ q j < q l ∧ q l ≤ m ∧ dist (q i) (q j) < eps n ∧ dist (q l) (q j) < eps n →
      dist (z i) (z j) < eps k ∨ dist (z j) (z l) < eps k) ∧
  (∀ i k : ℕ, ∃ n : ℕ, ∀ j,
    q i < q j ∧ dist (q j) (q i) < eps n → dist (z j) (z i) < eps k)

theorem good_meas [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] :
    MeasurableSet {z : ℕ → E | Good z} := by
  simp only [Good,ofPred_and,ofPred_forall,ofPred_exists]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun k =>
      MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun l =>
      MeasurableSet.iInter fun _ => ?_
    rw [ofPred_or]
    exact (measurableSet_lt ((measurable_pi_apply i).dist (measurable_pi_apply j))
      measurable_const).union (measurableSet_lt
        ((measurable_pi_apply j).dist (measurable_pi_apply l)) measurable_const)
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
      MeasurableSet.iUnion fun n => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ =>
        (measurableSet_lt ((measurable_pi_apply j).dist (measurable_pi_apply i)) measurable_const)

private theorem near {x y l : E} {e : ℝ} (hx : dist x l < e/2) (hy : dist y l < e/2) :
    dist x y < e := by
  exact (dist_triangle_right x y l).trans_lt ((add_lt_add hx hy).trans_eq (add_halves e))

theorem good_of_cad {x : ℝ≥0 → E} (h : IsCadlag x) : Good (x ∘ q) := by
  constructor
  · intro m k
    have localOsc (t : ℝ≥0) : ∃ U ∈ 𝓝 t, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
        a < b → b < c → dist (x a) (x b) < eps k ∨ dist (x b) (x c) < eps k := by
      obtain ⟨l,hl⟩ := h.tendsto_nhdsLT t
      have hr := (continuousWithinAt_Ioi_iff_Ici.mp (h.isRightContinuous t)).tendsto
      have hε := half_pos (eps_pos k)
      have H := (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hl _ hε)).and
        (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hr _ hε))
      refine ⟨_,H,?_⟩
      intro a ha b hb c hc hab hbc
      rcases lt_or_ge b t with ht|ht
      · exact Or.inl (near (ha.1 (hab.trans ht)) (hb.1 ht))
      · exact Or.inr (near (hb.2 ht) (hc.2 (ht.trans hbc.le)))
    choose U hu hu' using localOsc
    obtain ⟨d,hd,hd'⟩ := lebesgue_number_lemma_of_metric
      (c:=fun t => interior (U t)) (isCompact_Icc (a:=(0:ℝ≥0)) (b:=(m:ℝ≥0)))
      (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hu x)⟩)
    obtain ⟨n,hn⟩ := small hd
    refine ⟨n,fun i j l h => ?_⟩
    obtain ⟨t,ht⟩ := hd' (q j) ⟨zero_le,h.2.1.le.trans h.2.2.1⟩
    have hb := ht.trans interior_subset
    exact hu' t _ (hb (h.2.2.2.1.trans hn)) _ (hb (Metric.mem_ball_self hd))
      _ (hb (h.2.2.2.2.trans hn)) h.1 h.2.1
  · intro i k
    obtain ⟨d,hd,hs⟩ := Metric.mem_nhdsWithin_iff.mp
      (Metric.tendsto_nhds.mp (h.isRightContinuous (q i)).tendsto _ (eps_pos k))
    obtain ⟨n,hn⟩ := small hd
    exact ⟨n,fun j hj => hs ⟨hj.2.trans hn,hj.1⟩⟩

abbrev right (t : ℝ≥0) := comap q (𝓝[>] t)
abbrev left (t : ℝ≥0) := comap q (𝓝[<] t)

instance right_ne (t : ℝ≥0) : (right t).NeBot := by
  refine comap_neBot_iff.mpr fun s hs => ?_
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hb)
  exact ⟨n,h hn⟩

theorem left_ne {t : ℝ≥0} (ht : 0 < t) : (left t).NeBot := by
  refine comap_neBot_iff.mpr fun s hs => ?_
  obtain ⟨b,hb,h⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).mp hs
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hb)
  exact ⟨n,h hn⟩

theorem right_lim (t : ℝ≥0) : Tendsto q (right t) (𝓝 t) :=
  (tendsto_comap (f:=q) (x:=𝓝[>] t)).mono_right nhdsWithin_le_nhds

theorem left_lim (t : ℝ≥0) : Tendsto q (left t) (𝓝 t) :=
  (tendsto_comap (f:=q) (x:=𝓝[<] t)).mono_right nhdsWithin_le_nhds

variable {z : ℕ → E}

private theorem cauchy_criterion {F : Filter ℕ} [F.NeBot] (R : ℕ → ℕ → Prop)
    (H : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ → Prop, (∀ᶠ i in F, B i) ∧
      (∀ l, B l → ∀ᶠ i in F, R i l) ∧
      ∀ i j l, B i → B j → B l → R i j → R j l →
        dist (z i) (z j) < ε/2 ∨ dist (z j) (z l) < ε/2) :
    Cauchy (map z F) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
  obtain ⟨B,hB,hR,h⟩ := H ε hε
  suffices ∃ i, ∀ᶠ n in F, dist (z n) (z i) < ε/2 by
    obtain ⟨i,hi⟩ := this
    exact ⟨Metric.ball (z i) (ε/2),hi,fun _ hx _ hy => near hx hy⟩
  obtain ⟨l,hl⟩ := hB.exists
  by_cases a : ∀ j, B j → R j l → dist (z j) (z l) < ε/2
  · refine ⟨l,?_⟩
    filter_upwards [hB,hR l hl] with j hj hr using a j hj hr
  push Not at a
  obtain ⟨j,hj,hr,hbad⟩ := a
  refine ⟨j,?_⟩
  filter_upwards [hB,hR j hj] with i hi hir using
    (h i j l hi hj hl hir hr).resolve_right (not_lt.mpr hbad)

private theorem triple (h : Good z) (t : ℝ≥0) {e : ℝ} (he : 0 < e) :
    ∃ U ∈ 𝓝 t, ∀ i j l, q i ∈ U → q j ∈ U → q l ∈ U → q i < q j → q j < q l →
        dist (z i) (z j) < e/2 ∨ dist (z j) (z l) < e/2 := by
  obtain ⟨m,hm⟩ := exists_nat_gt t
  obtain ⟨k,hk⟩ := small (half_pos he)
  obtain ⟨n,hn⟩ := h.1 m k
  refine ⟨Metric.ball t (eps n/2) ∩ Iio m,
    inter_mem (Metric.ball_mem_nhds _ (half_pos (eps_pos n))) (gt_mem_nhds hm),?_⟩
  intro i j l hi hj hl hij hjl
  exact (hn i j l ⟨hij,hjl,le_of_lt hl.2,near hi.1 hj.1,near hl.1 hj.1⟩).imp
    (fun a => a.trans hk) (fun a => a.trans hk)

theorem right_cauchy (h : Good z) (t : ℝ≥0) : Cauchy (map z (right t)) := by
  apply cauchy_criterion (fun i j => q i < q j)
  intro ε hε
  obtain ⟨U,hu,H⟩ := triple h t hε
  refine ⟨fun i => q i ∈ U ∧ t < q i,?_,fun l hl => (right_lim t).eventually
    (gt_mem_nhds hl.2),fun i j l hi hj hl => H i j l hi.1 hj.1 hl.1⟩
  exact ((right_lim t).eventually hu).and ((tendsto_comap (f:=q) (x:=𝓝[>] t)).eventually
    self_mem_nhdsWithin)

theorem left_cauchy (h : Good z) {t : ℝ≥0} (ht : 0 < t) : Cauchy (map z (left t)) := by
  let := left_ne ht
  apply cauchy_criterion (fun i j => q j < q i)
  intro ε hε
  obtain ⟨U,hu,H⟩ := triple h t hε
  refine ⟨fun i => q i ∈ U ∧ q i < t,?_,fun l hl => (left_lim t).eventually
    (lt_mem_nhds hl.2),?_⟩
  · exact ((left_lim t).eventually hu).and ((tendsto_comap (f:=q) (x:=𝓝[<] t)).eventually
      self_mem_nhdsWithin)
  · intro i j l hi hj hl hij hjl
    rw [dist_comm (z i),dist_comm (z j) (z l),or_comm]
    exact H l j i hl.1 hj.1 hi.1 hjl hij

end Stamp
end Unified.Local16.Strong
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal ENNReal Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
namespace Stamp

variable {E : Type*} [MetricSpace E] {z : ℕ → E} {x : ℝ≥0 → E}

theorem extend_lim {U : Set ℝ≥0} (ho : IsOpen U)
    (hx : ∀ t, Tendsto z (right t) (𝓝 (x t)))
    {t : ℝ≥0} {l : E} (hz : Tendsto z (comap q (𝓝[U] t)) (𝓝 l)) :
    Tendsto x (𝓝[U] t) (𝓝 l) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have H := eventually_comap.mp (Metric.tendsto_nhds.mp hz _ (half_pos he))
  obtain ⟨V,hV,hv⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp H)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hv.1.mem_nhds hv.2),
    self_mem_nhdsWithin] with s hs hs'
  have hm : ∀ᶠ i in right s, dist (z i) l ≤ ε/2 := by
    filter_upwards [(right_lim s).eventually (hv.1.mem_nhds hs),
      (right_lim s).eventually (ho.mem_nhds hs')] with i hi hi'
    exact (hV hi hi' i rfl).le
  exact lt_of_le_of_lt (le_of_tendsto ((hx s).dist tendsto_const_nhds) hm) (half_lt_self he)

theorem good_extension [CompleteSpace E] (h : Good z) :
    ∃ x : ℝ≥0 → E, IsCadlag x ∧ x ∘ q = z := by
  have H (t : ℝ≥0) : ∃ l, Tendsto z (right t) (𝓝 l) :=
    cauchy_iff_exists_le_nhds.mp (right_cauchy h t)
  choose x hx using H
  refine ⟨x,⟨fun t => extend_lim isOpen_Ioi hx (hx t),fun t => ?_⟩,funext fun i => ?_⟩
  · rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from zero_le) with rfl|ht
    · exact ⟨x 0,by simp⟩
    · let := left_ne ht
      obtain ⟨l,hl⟩ := cauchy_iff_exists_le_nhds.mp (left_cauchy h ht)
      exact ⟨l,extend_lim isOpen_Iio hx hl⟩
  · apply tendsto_nhds_unique (hx (q i))
    refine Metric.tendsto_nhds.mpr fun e he => ?_
    obtain ⟨k,hk⟩ := small he
    obtain ⟨n,hn⟩ := h.2 i k
    filter_upwards [Metric.tendsto_nhds.mp (right_lim (q i)) _ (eps_pos n),
      (tendsto_comap (f:=q) (x:=𝓝[>] q i)).eventually self_mem_nhdsWithin]
      with j hj hji using (hn j ⟨hji,hj⟩).trans hk

abbrev Rows (E : Type*) [TopologicalSpace E] := {x : ℝ≥0 → E // IsCadlag x}

def project (p : Rows E) := p.val ∘ q

theorem project_inj : Function.Injective (project (E:=E)) := by
  intro x y he
  refine Subtype.ext (funext fun t => ?_)
  have hx : Tendsto (project x) (right t) (𝓝 (x.val t)) :=
    (x.property.isRightContinuous t).tendsto.comp tendsto_comap
  rw [he] at hx
  exact tendsto_nhds_unique hx ((y.property.isRightContinuous t).tendsto.comp tendsto_comap)

theorem project_range [CompleteSpace E] :
    range (project (E:=E)) = {z | Good z} := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact good_of_cad p.property
  · intro h
    obtain ⟨f,hf,he⟩ := good_extension h
    exact ⟨⟨f,hf⟩,he⟩

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
theorem evaluation {A : Type*} [MeasurableSpace A] {f : A → Rows E}
    (h : ∀ i, Measurable fun x => (f x).val (q i)) :
    Measurable f := by
  apply Measurable.subtype_mk
  refine measurable_pi_iff.mpr fun t => ?_
  obtain ⟨u,hu⟩ := Filter.exists_seq_tendsto (right t)
  apply measurable_of_tendsto_metrizable (f:=fun n x => (f x).val (q (u n))) (fun n => h (u n))
  exact tendsto_pi_nhds.mpr fun a => ((f a).property.isRightContinuous t).tendsto.comp
    (tendsto_comap.comp hu)

noncomputable def projectEquiv : Rows E ≃ᵐ range (project (E:=E)) := by
  let e := Equiv.ofInjective project (project_inj (E:=E))
  refine ⟨e,?_,?_⟩
  · have hm : Measurable (project (E:=E)) := by
      apply measurable_pi_iff.mpr
      intro i
      exact (measurable_pi_apply (q i)).comp measurable_subtypeVal
    exact hm.subtype_mk (h:=fun x => mem_range_self x)
  · apply evaluation
    intro i
    have h (x : range (project (E:=E))) : project (e.symm x) = x.val :=
      congrArg Subtype.val (e.apply_symm_apply x)
    change Measurable fun x => project (e.symm x) i
    simp_rw [h]
    exact (measurable_pi_apply i).comp measurable_subtypeVal

theorem standard_of_equiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace B] (e : A ≃ᵐ B) : StandardBorelSpace A := by
  have hc := e.measurableEmbedding.comap_eq
  have hb := eq_borel_upgradeStandardBorel B
  let := upgradeStandardBorel B
  let := TopologicalSpace.induced e inferInstance
  let : BorelSpace A := ⟨by
    rw [borel_comap]
    exact hc.symm.trans (congrArg (MeasurableSpace.comap e) hb)⟩
  let : PolishSpace A := e.toEquiv.polishSpace_induced
  infer_instance

theorem rows_standard [CompleteSpace E] : StandardBorelSpace (Rows E) := by
  have hm : MeasurableSet (range (project (E:=E))) := by rw [project_range]; exact good_meas
  let := hm.standardBorel
  exact standard_of_equiv projectEquiv

end Stamp

theorem cad_standard : StandardBorelSpace Cad := by
  let := Stamp.state_polish
  let := TopologicalSpace.upgradeIsCompletelyMetrizable State
  exact Stamp.rows_standard (E:=State)

end Unified.Local16.Strong
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
local instance cad_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩
variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]

/-- The noise array comes first in the joint distribution. -/
abbrev Reader (E : Type*) := State × E → Cad
abbrev Laws (E : Type*) [MeasurableSpace E] := Kernel State (E × Cad)
def Carries (K : Laws E) (f : Reader E) : Prop :=
  ∀ μ, ∀ᵐ z ∂K μ, f (μ,z.1) = z.2

section
attribute [local instance] cad_standard
variable {K : Laws E} [IsMarkovKernel K] {f : Reader E}

/-- The hypothesis only concerns the disintegration at each fixed start.
This use of kernel disintegration gives a single jointly measurable choice
without any uniformity requirement on the exceptional sets. -/
theorem select (K : Laws E) [IsMarkovKernel K]
    (hd : ∀ μ, ∀ᵐ a ∂(K μ).fst, ∃ p, (K μ).condKernel a = Measure.dirac p) :
    ∃ f : Reader E, Measurable f ∧ Carries K f := by
  let e := embeddingReal Cad
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal Cad
  let inv := Function.extend e id (fun _ => Classical.arbitrary Cad)
  have hi : Measurable inv := he.measurable_extend measurable_id measurable_const
  let g := fun z : State × E => ∫ p, e p ∂K.condKernel z
  have hg : Measurable g := (he.measurable.stronglyMeasurable.integral_kernel
    (κ:=K.condKernel)).measurable
  refine ⟨inv ∘ g,hi.comp hg,fun μ => ?_⟩
  have h := Kernel.condKernel_apply_eq_condKernel K μ
  rw [Kernel.fst_apply] at h
  have hd' := hd μ
  suffices ∀ᵐ z ∂(K μ).fst ⊗ₘ (K μ).condKernel, (inv ∘ g) (μ,z.1) = z.2 by
    rwa [Measure.disintegrate] at this
  refine Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun
    ((hi.comp hg).comp (measurable_const.prodMk measurable_fst)) measurable_snd) ?_
  filter_upwards [h,hd'] with a ha hd
  obtain ⟨p,hp⟩ := hd
  change K.condKernel (μ,a) = (K μ).condKernel a at ha
  rw [hp,ae_dirac_eq]
  change inv (∫ y, e y ∂K.condKernel (μ,a)) = p
  rw [ha,hp,integral_dirac]
  exact he.injective.extend_apply id (fun _ => Classical.arbitrary Cad) p

omit [StandardBorelSpace E] [IsMarkovKernel K] in
theorem canonical (hf : Measurable f) (hs : Carries K f)
    (μ : State) {ρ : Measure E} (he : (K μ).fst = ρ) :
    ρ.map (fun a => (a,f (μ,a))) = K μ := by
  have hm : Measurable (fun a : E => (a,f (μ,a))) :=
    measurable_id.prodMk (hf.comp measurable_prodMk_left)
  rw [← he,Measure.fst,Measure.map_map hm measurable_fst]
  have hh : (fun z : E × Cad => (z.1,f (μ,z.1))) =ᵐ[K μ] id :=
    (hs μ).mono fun z hz => Prod.ext rfl hz
  exact (Measure.map_congr hh).trans Measure.map_id

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {N : Ω → E}
  {X Y : Ω → Cad} {μ ν : State}

omit [StandardBorelSpace E] [IsMarkovKernel K] in
theorem realizes (hs : Carries K f)
    (hm : AEMeasurable (fun ω => (N ω,X ω)) P)
    (hl : P.map (fun ω => (N ω,X ω)) = K μ) :
    ∀ᵐ ω ∂P, f (μ,N ω) = X ω := by
  have he := hs μ
  rw [← hl] at he
  exact ae_of_ae_map hm he

omit [StandardBorelSpace E] [IsMarkovKernel K] in
/-- Order simultaneous in time for a fixed pair of starts. The sample space
of the weak ordered pair does not need any regularity assumption. -/
theorem ordered_map (hf : Measurable f) (hs : Carries K f)
    {ρ : Measure E} (hN : AEMeasurable N P) (hr : P.map N = ρ)
    (hx : AEMeasurable (fun ω => (N ω,X ω)) P) (hy : AEMeasurable (fun ω => (N ω,Y ω)) P)
    (h1 : P.map (fun ω => (N ω,X ω)) = K μ) (h2 : P.map (fun ω => (N ω,Y ω)) = K ν)
    (ho : ∀ᵐ ω ∂P, Dom (X ω).val (Y ω).val) :
    ∀ᵐ a ∂ρ, Dom (f (μ,a)).val (f (ν,a)).val := by
  have hm : Measurable (fun a : E => (f (μ,a),f (ν,a))) :=
    (hf.comp measurable_prodMk_left).prodMk (hf.comp measurable_prodMk_left)
  rw [← hr]
  refine (ae_map_iff (p:=fun a => Dom (f (μ,a)).val (f (ν,a)).val) hN (hm dom_meas)).mpr ?_
  filter_upwards [realizes hs hx h1,realizes hs hy h2,ho] with ω hx' hy' h
  change Dom (f (μ,N ω)).val (f (ν,N ω)).val
  rw [hx',hy']
  exact h

/-- The continuation can live on a different space for each conditional
start. It suffices that its conditional law is *some* admissible weak law.
No path identification or restart identity enters as a premise. -/
theorem restart [Nonempty E] [IsProbabilityMeasure P] (hf : Measurable f) (hs : Carries K f)
    (r : ℝ≥0) {tail : Ω → Cad}
    (ht : ∀ᵐ ω ∂P, ∀ t, (tail ω).val t = (X ω).val (r+t))
    (hm : AEMeasurable (fun ω => ((X ω).val r,N ω,tail ω)) P)
    (Weak : State → Measure (E × Cad) → Prop)
    (unique : ∀ ν L, Weak ν L → L = K ν)
    (hc : let J := P.map (fun ω => ((X ω).val r,N ω,tail ω))
          ∀ᵐ ν ∂J.fst, Weak ν (J.condKernel ν)) :
    ∀ᵐ ω ∂P, ∀ t, (X ω).val (r+t) = (f ((X ω).val r,N ω)).val t := by
  let J := P.map (fun ω => ((X ω).val r,N ω,tail ω))
  have : IsProbabilityMeasure J := by unfold J; infer_instance
  have h : ∀ᵐ z ∂J.fst ⊗ₘ J.condKernel, f (z.1,z.2.1) = z.2.2 := by
    refine Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun
      (hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      (measurable_snd.comp measurable_snd)) ?_
    filter_upwards [hc] with ν hv
    rw [unique ν _ hv]
    exact hs ν
  rw [Measure.disintegrate] at h
  filter_upwards [ht,ae_of_ae_map hm h] with ω hω he t
  change f ((X ω).val r,N ω) = tail ω at he
  rw [he,hω t]

end
end Unified.Local16.Strong
