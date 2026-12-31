import N2StableMarginal
import N3GaussianMarginal
import Actual.LiftDriver
import Actual.Cuts
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Actual.WhiteExtension

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology
noncomputable section
namespace Group17.Noise
open SHEClosed.Actual SHEClosed.Actual.Limit SheTheorem Stable
open Group17.StableArray SHEClosed.Actual.Tight PathSpace TopologicalSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {k d : ℕ}

/-- A whole retained (or relabelled) finite reading sees only its original side. -/
theorem sheet_side (D : MarkedPRM a P F) (L : Layer a k) {c : Side} (i : Sheet c) :
    Measurable[evaluations D c] (sheetRead D L i) := by
  let s := startQ i.1
  let t := stopQ i.1
  let x : ℝ := i.1.2.1
  let y : ℝ := i.1.2.2
  let H := integrand L s t x y
  let B := {p : Point | p.1 ≤ t}
  have hb : MeasurableSet B := measurableSet_le measurable_fst measurable_const
  have hm : Measurable H := by
    have h : Measurable (strip s t x y) :=
      measurable_const.indicator (measurableSet_Ioc.prod measurableSet_Ioc)
    exact (h.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((weight_meas L).comp measurable_snd.snd)
  have hn (p : Point) : 0 ≤ H p := by
    apply mul_nonneg
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · exact Set.indicator_nonneg (fun z hz => (L.limits z hz).1) _
  have he : (fun ω => (∫⁻ p in B ∩ region c, ENNReal.ofReal (H p) ∂D.N ω).toReal)
      =ᵐ[P] (fun ω => ∫ p in B, H p ∂D.N ω) := by
    filter_upwards [D.positive_marks] with ω hω
    rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.aestronglyMeasurable,
      ← setIntegral_indicator (region_meas c)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hω] with p hp
    by_cases h : (p.1,p.2.1) ∈ Ioc s t ×ˢ Ioc x y
    · exact indicator_of_mem (show p ∈ region c from
        ⟨i.2.2.2.2 h.1,mem_univ _,hp⟩) _
    · simp [H,integrand,strip,h,indicator]
  have hh := meas_congr (P := P) le_sup_right
    (((Measure.measurable_lintegral hm.ennreal_ofReal).comp
      (restricted_meas D (c := c) hb)).ennreal_toReal) he
  unfold sheetRead
  rw [← read_eq]
  have hcomp : Measurable[evaluations D c] (fun _ : Ω => ∫ p in B, H p ∂intensity a) :=
    measurable_const
  exact hh.sub hcomp

theorem stable_side (D : MarkedPRM a P F) (hk : 0 < k) (c : Side) :
    Measurable[evaluations D c] (stableFinite D hk c) := by
  apply Measurable.prodMk
  · apply @Measurable.of_eval Ω (Sheet c) (fun _ => ℝ) (evaluations D c) _
    intro i
    exact sheet_side D (truncated a hk) i
  · apply @Measurable.of_eval Ω (Address c) (fun _ => ℝ) (evaluations D c) _
    intro i
    have hc := window_count D (c := c) (Driven.pullback _ (counter a hk i))
      (fun _ h => (i.2.2.2.2.2.2 h.1).1)
    exact (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hc

theorem gaussian_side (D : MarkedPRM a P F) (hk : 0 < k) (c : Side) :
    Measurable[evaluations D c] (gaussianFinite D hk c) := by
  apply @Measurable.of_eval Ω (Sheet c) (fun _ => ℝ) (evaluations D c) _
  exact fun i => sheet_side D (atomic a hk) i

def whiteProj (c : Side) (x : Sheet .all → ℝ) : Sheet c → ℝ :=
  fun i => x (includeSheet i)

lemma cont_proj (c : Side) : Continuous (project c) :=
  (continuous_pi fun i => (continuous_apply (includeSheet i)).comp continuous_fst).prodMk
    (continuous_pi fun i => (continuous_apply (includeAddress i)).comp continuous_snd)

lemma cont_white (c : Side) : Continuous (whiteProj c) :=
  continuous_pi fun i => continuous_apply (includeSheet i)

abbrev Vec (d : ℕ) := Fin d → Space

/-- One trajectory vector, driven by a single marked input at the given level. -/
def vectorAt (D : MarkedPRM a P F) (L : Layer a k) {b₀ γ : ℝ}
    (μ : Fin d → FiniteMeasure ℝ) (b : Scheme b₀) (hk : 0 < k) (h : Admissible b₀ γ)
    (ω : Ω) : Vec d := fun i => (pairAt D L (μ i) b hk h.range ω).1

def view (d : ℕ) (t : ℝ≥0) (v : Vec d) : Fin d → SeqR := fun i => pastField t (v i)

theorem vector_meas [F.IsComplete P] (D : MarkedPRM a P F) (L : Layer a k) {b₀ γ : ℝ}
    (μ : Fin d → FiniteMeasure ℝ) (b : Scheme b₀) (hk : 0 < k) (h : Admissible b₀ γ) :
    Measurable (vectorAt D L μ b hk h) :=
  measurable_pi_iff.mpr fun i => (pairAt_meas D L (μ i) b hk h.range).fst

theorem vector_past [F.IsComplete P] (D : MarkedPRM a P F) (L : Layer a k) {b₀ γ : ℝ}
    (μ : Fin d → FiniteMeasure ℝ) (b : Scheme b₀) (hk : 0 < k) (h : Admissible b₀ γ)
    (t : ℝ≥0) :
    Measurable[F t] (view d t ∘ vectorAt D L μ b hk h) := by
  apply @Measurable.of_eval Ω (Fin d) (fun _ => SeqR) (F t) _
  exact fun i => (SHEClosed.Actual.Tight.past_meas D L (μ i) b hk h t).fst

section cut
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    {E U V : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace U] [MetrizableSpace U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [MetrizableSpace V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    {Z : ∀ n, Ωn n → Vec d} {A : ∀ n, Ωn n → E}
    {X : Ω → Vec d} {Y : Ω → E}

def atCut (d : ℕ) (t : ℝ≥0) (p : E → U) (z : E × Vec d) := (view d t z.2,p z.1)

/-- The rational-cut factorization argument in the native split Pi coordinates.
The finite-level independence is derived from the very same marked input. -/
theorem cut_from_driver (B : ∀ n, MarkedPRM a (Pn n) (Fn n)) (r : ℚ) (hr : 0 ≤ r)
    {p : E → U} {q : E → V} (hp : Continuous p) (hq : Continuous q)
    (hv : ∀ n, Measurable[Fn n (r:ℝ).toNNReal] (view d (r:ℝ).toNNReal ∘ Z n))
    (h₁ : ∀ n, Measurable[evaluations (B n) (.past r)] (p ∘ A n))
    (h₂ : ∀ n, Measurable[evaluations (B n) (.future r)] (q ∘ A n))
    (law : TendstoInDistribution (fun n ω => (A n ω,Z n ω)) atTop
      (fun ω => (Y ω,X ω)) Pn P) :
    IndepFun (fun ω => (view d (r:ℝ).toNNReal (X ω),p (Y ω))) (q ∘ Y) P := by
  have hf : Continuous (atCut d (r:ℝ).toNNReal p) :=
    (continuous_pi fun i => (pastField_cont _).comp
      ((continuous_apply i).comp continuous_snd)).prodMk (hp.comp continuous_fst)
  apply pass_factor hf (hq.comp continuous_fst) law
  intro n
  exact indep_of_indep_of_le (future_indep (B n) r hr)
    ((hv n).prodMk ((h₁ n).mono (evaluations_past (B n) r hr) le_rfl)).comap_le
    (h₂ n).comap_le
end cut

end Group17.Noise
end
#print axioms Group17.Noise.cut_from_driver
#print axioms Group17.Noise.vector_past
#print axioms Group17.Noise.stable_side
#print axioms Group17.Noise.gaussian_side

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology
noncomputable section
namespace Group17.Noise
open SHEClosed.Actual SHEClosed.Actual.Limit SheTheorem Stable
open Group17.StableArray SHEClosed.Actual.Tight PathSpace TopologicalSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {k d : ℕ}


abbrev Lift (q : ProbabilityMeasure (Ω × Vec d)) :=
  NullMeasurableSpace (Ω × Vec d) (q : Measure (Ω × Vec d))

abbrev law (q : ProbabilityMeasure (Ω × Vec d)) : Measure (Lift q) :=
  (q : Measure (Ω × Vec d)).completion

instance lawProb (q : ProbabilityMeasure (Ω × Vec d)) : IsProbabilityMeasure (law q) :=
  ⟨measure_univ (μ := (q : Measure (Ω × Vec d)))⟩

def old (q : ProbabilityMeasure (Ω × Vec d)) (ω : Lift q) : Ω := ω.1
def fields (q : ProbabilityMeasure (Ω × Vec d)) (ω : Lift q) : Vec d := ω.2

def liftPair (q : ProbabilityMeasure (Ω × Vec d)) (x : Lift q) : Ω × Vec d := x

theorem lift_pres (q : ProbabilityMeasure (Ω × Vec d)) :
    MeasurePreserving (liftPair q) (law q) (q : Measure (Ω × Vec d)) := by
  have h : Measurable (liftPair q) := (measurable_id.nullMeasurable (μ := (q : Measure (Ω × Vec d)))).measurable'
  refine ⟨h,?_⟩
  ext s hs
  rw [Measure.map_apply h hs]
  rfl

theorem fields_meas (q : ProbabilityMeasure (Ω × Vec d)) : Measurable (fields q) :=
  (lift_pres q).measurable.snd

section joint
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {E : Type} [TopologicalSpace E] [MetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {Z : ∀ n, Ωn n → Vec d} {A : ∀ n, Ωn n → E} {Y : Ω → E}

/-- Attach the conditional law of the vector to the given driver; no new input
process is sampled. The first projection still preserves the old probability. -/
theorem joint_extension (hy : Measurable Y) (ha : ∀ n, Measurable (A n))
    (hz : ∀ n, Measurable (Z n)) (ht : TightRV Pn Z)
    (hm : TendstoInDistribution A atTop Y Pn P) (ht' : TightRV Pn A) :
    ∃ (φ : ℕ → ℕ) (q : ProbabilityMeasure (Ω × Vec d)), StrictMono φ ∧
      MeasurePreserving (old q) (law q) P ∧
      TendstoInDistribution (fun n ω => (A (φ n) ω,Z (φ n) ω)) atTop
        (fun ω => (Y (old q ω),fields q ω)) (fun n => Pn (φ n)) (law q) := by
  let : Nonempty Space := ⟨PathSpace.encode 0⟩
  obtain ⟨ν,φ,hφ,hl⟩ := (ht'.pair ht).subseq (fun n => (ha n).prodMk (hz n))
  let ρ : Measure (E × Vec d) := ν
  have hρ : ρ.fst = P.map Y := by
    have hs := (hl.continuous_comp continuous_fst).tendsto
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hs (hm.tendsto.comp hφ.tendsto_atTop))
  let K := ρ.condKernel
  let R := P.compProd (K.comap Y hy)
  let q : ProbabilityMeasure (Ω × Vec d) := R.toProbabilityMeasure
  have hold : MeasurePreserving (Prod.fst : Ω × Vec d → Ω) R P := ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have he : MeasurePreserving (fun z : Ω × Vec d => (Y z.1,z.2)) R ρ := by
    have h : Measurable (fun z : Ω × Vec d => (Y z.1,z.2)) :=
      (hy.comp measurable_fst).prodMk measurable_snd
    refine ⟨h,?_⟩
    trans (P.map Y).compProd K
    · ext s hs
      rw [Measure.map_apply h hs,Measure.compProd_apply (h hs),Measure.compProd_apply hs,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hy]
      rfl
    · rw [← hρ]
      exact ρ.disintegrate K
  have hp := he.comp (lift_pres q)
  have hm' : Measurable (fun ω => (Y (old q ω),fields q ω)) := hp.measurable
  have : IsProbabilityMeasure ((law q).map (fun ω => (Y (old q ω),fields q ω))) :=
    ⟨by rw [Measure.map_apply hm' MeasurableSet.univ,preimage_univ,measure_univ]⟩
  refine ⟨φ,q,hφ,hold.comp (lift_pres q),hl.forall_aemeasurable,hp.measurable.aemeasurable,?_⟩
  have heq : ((ν:Measure (E × Vec d)).map id).toProbabilityMeasure =
      ((law q).map (fun ω => (Y (old q ω),fields q ω))).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_id.trans hp.map_eq.symm)
  rw [← heq]
  exact hl.tendsto
end joint

end Group17.Noise
end
#print axioms Group17.Noise.joint_extension

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology
noncomputable section
namespace Group17.Noise
open SHEClosed.Actual SHEClosed.Actual.Limit SheTheorem Stable
open Group17.StableArray SHEClosed.Actual.Tight PathSpace TopologicalSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {k d : ℕ}

variable {X : Ω → Vec d}

def coord (X : Ω → Vec d) (i : Fin d) (ω : Ω) := X ω i

lemma coord_meas (hx : Measurable X) (i : Fin d) : Measurable (coord X i) :=
  (measurable_pi_apply i).comp hx

/-- The observation balls end before the cut; the equality is in the density space. -/
lemma observe_kept {c : Node} {t : ℝ≥0} (j : ℕ) (hc : 2 ≤ c.1)
    (hs : start j c ≤ t) (e : Space) :
    observe j c (kept t e) = observe j c e := by
  have hi : Limit.past j c ⊆ Limit.strip (start j c) := by
    rw [Limit.strip,start_eq hc]
    exact earlier hc
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have hu : Limit.past j c ⊆ Limit.strip n :=
    fun _ hp => ⟨⟨(hi hp).1.1,(hi hp).1.2.trans (NNReal.coe_le_coe.mpr (hs.trans hn.le))⟩,trivial⟩
  have he := kept_exact t e n
  rw [on_strip] at he
  rw [observe,observe,coeff,coeff,setAverage_eq,setAverage_eq]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono hu le_rfl) he,
    ae_restrict_mem (μ := (volume : Measure Plane)) (show MeasurableSet (Limit.past j c) from
      measurableSet_closedBall)] with z hz h
  have ht : z.1.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe).mpr
    ((hi h).1.2.trans (NNReal.coe_le_coe.mpr hs))
  exact hz.trans (indicator_of_mem (show z ∈ {z : Plane | z.1.toNNReal ≤ t} from ht) _)

lemma seen_kept (Z : Ω → Space) (hz : Measurable Z) (t : ℝ≥0) :
    seen Z t = MeasurableSpace.comap (kept t ∘ Z) inferInstance := by
  refine le_antisymm ?_ (kept_meas (F := pastFilter hz) hz (fun _ => le_rfl) t).comap_le
  refine iSup_le fun j => iSup_le fun c => iSup_le fun hc => iSup_le fun hs => ?_
  rw [show observe j c ∘ Z = observe j c ∘ (kept t ∘ Z) from
      funext fun _ => (observe_kept j hc hs _).symm,← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (observe_cont hc j).measurable.comap_le

def base (G : Filtration ℝ≥0 m) (hx : Measurable X) : Filtration ℝ≥0 m where
  seq t := G t ⊔ ⨆ i, seen (coord X i) t
  mono' _ _ h := sup_le_sup (G.mono h) (iSup_mono fun i =>
    (pastFilter (coord_meas hx i)).mono h)
  le' t := sup_le (G.le t) (iSup_le fun i => (pastFilter (coord_meas hx i)).le t)

theorem base_exact (G : Filtration ℝ≥0 m) (hx : Measurable X) (t : ℝ≥0) :
    base G hx t = G t ⊔ ⨆ i, MeasurableSpace.comap (kept t ∘ coord X i) inferInstance := by
  change G t ⊔ (⨆ i, seen (coord X i) t) = _
  simp_rw [fun i => seen_kept _ (coord_meas hx i) t]

def Represents (P : Measure Ω) (X : Ω → Vec d) (J : Filtration ℝ≥0 m) : Prop :=
  ∀ i, Paths.PredictableField J.predictable (display (coord X i)) ∧
    path (display (coord X i)) = coord X i ∧ LocalField P (display (coord X i)) ∧
    (∀ (s : ℝ≥0) (ω : Ω) (x : ℝ), 0 ≤ display (coord X i) s ω x) ∧
    ∀ t, Measurable[J t] (kept t ∘ coord X i)

omit [IsProbabilityMeasure P] in
theorem represents [P.IsComplete] (G : Filtration ℝ≥0 m) (hx : Measurable X) :
    Represents P X (usual P (base G hx)) := by
  intro i
  have hh : pastFilter (coord_meas hx i) ≤ usual P (base G hx) := by
    intro t
    exact le_trans (le_sup_of_le_right (le_iSup (fun j => seen (coord X j) t) i))
      (le_usual (P := P) (base G hx) t)
  exact ⟨display_pred hh,path_display hh,display_local hh,fun _ _ _ => bot_le,
    kept_meas (coord_meas hx i) hh⟩

variable {G : Filtration ℝ≥0 m} {H : ℝ≥0 → MeasurableSpace Ω}

theorem through_cuts [P.IsComplete] (J : Filtration ℝ≥0 m)
    (hl : ∀ s, H s ≤ m) (hm : Antitone H)
    (hb : ∀ t, H t ≤ aug P (⨆ s : Ioi t, H s))
    (hi : ∀ r : ℚ, 0 ≤ r → Indep (J (r:ℝ).toNNReal) (H (r:ℝ).toNNReal) P)
    (t : ℝ≥0) : Indep (usual P J t) (H t) P := by
  let U := usual P J t
  let : MeasurableSpace Ω := m
  let K := fun s : Ioi t => H s
  have hf (s : Ioi t) : Indep (K s) U P := by
    obtain ⟨r,hr,hs⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr s.property)
    have hp : 0 ≤ (r:ℝ) := t.coe_nonneg.trans hr.le
    have ht : t < (r:ℝ).toNNReal := NNReal.coe_lt_coe.mp (by
      rw [Real.coe_toNNReal _ hp]; exact hr)
    have hlu : U ≤ aug P (J (r:ℝ).toNNReal) := by
      unfold U usual
      rw [Filtration.rightCont_eq]
      exact iInf_le_of_le _ (iInf_le_of_le ht le_rfl)
    have hh : (r:ℝ).toNNReal ≤ s.val := Real.toNNReal_le_iff_le_coe.mpr hs.le
    exact indep_of_indep_of_le (aug_indep (hi r (by exact_mod_cast hp))).symm
      ((hm hh).trans (le_aug P _)) hlu
  have he := indep_iSup_of_antitone hf (fun s => hl s) ((usual P J).le t)
    (show Antitone K from fun _ _ h => hm h)
  exact indep_of_indep_of_le (aug_indep he.symm) (le_aug P U) (hb t)

omit [IsProbabilityMeasure P] in
theorem past_below {E : Type*} [MeasurableSpace E] {t : ℝ≥0}
    (hx : Measurable X) (Y : Ω → E)
    (hg : G t ≤ aug P (MeasurableSpace.comap Y inferInstance)) :
    base G hx t ≤ aug P (MeasurableSpace.comap
      (fun ω => (view d t (X ω),Y ω)) inferInstance) := by
  let R := MeasurableSpace.comap (fun ω => (view d t (X ω),Y ω)) inferInstance
  let : MeasurableSpace Ω := m
  have h : Measurable[R] (fun ω => (view d t (X ω),Y ω)) := Measurable.of_comap_le le_rfl
  refine sup_le (hg.trans (aug_mono h.snd.comap_le)) (iSup_le fun i => ?_)
  exact (field_le (coord X i) t).trans (((measurable_pi_apply i).comp h.fst).comap_le.trans
    (le_aug P R))

end Group17.Noise
end
#print axioms Group17.Noise.base_exact
#print axioms Group17.Noise.represents
#print axioms Group17.Noise.through_cuts

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology
noncomputable section
namespace Group17.Noise
open SHEClosed.Actual SHEClosed.Actual.Limit SheTheorem Stable
open Group17.StableArray SHEClosed.Actual.Tight PathSpace TopologicalSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {k d : ℕ}


variable {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {Y : Λ → Ω} {X : Λ → Vec d} (D : MarkedPRM a P F)

def markPast (hy : MeasurePreserving Y Q P) : Filtration ℝ≥0 l where
  seq t := ⨆ A : {A : Window a // ∀ p ∈ A.carrier, p.1 ≤ t},
    MeasurableSpace.comap (D.count A.1 ∘ Y) inferInstance
  mono' _ _ h := iSup_le fun A => le_iSup_of_le
    ⟨A.1,fun p hp => (A.2 p hp).trans h⟩ le_rfl
  le' _ := iSup_le fun A => ((D.measurable A.1).comp hy.measurable).comap_le

omit [IsProbabilityMeasure Q] in
lemma mark_side (hy : MeasurePreserving Y Q P) (c : Side) (A : Window a)
    (h : ∀ p ∈ A.carrier, p.1 ∈ times c) :
    Measurable[aug Q (MeasurableSpace.comap (fullArray D c ∘ Y) inferInstance)]
      (D.count A ∘ Y) := by
  obtain ⟨g,hg,he⟩ := fullArray_factor D (window_count D A h)
  exact aug_meas (hg.comp (Measurable.of_comap_le le_rfl :
    Measurable[MeasurableSpace.comap (fullArray D c ∘ Y) inferInstance]
      (fullArray D c ∘ Y))) (hy.quasiMeasurePreserving.ae he)

abbrev markFil [Q.IsComplete] (hy : MeasurePreserving Y Q P) (hx : Measurable X) :=
  usual Q (base (markPast D hy) hx)

def MarkCuts (Q : Measure Λ) (X : Λ → Vec d) (Y : Λ → Ω) :=
  ∀ r : ℚ, 0 ≤ r → IndepFun
    (fun ω => (view d (r:ℝ).toNNReal (X ω), fullArray D (.past r) (Y ω)))
    (fullArray D (.future r) ∘ Y) Q

theorem mark_future [Q.IsComplete] (hy : MeasurePreserving Y Q P)
    (hx : Measurable X) (hi : MarkCuts D Q X Y) (t : ℝ≥0) :
    Indep (markFil D hy hx t) (futureCounts (fun A => D.count A ∘ Y) t) Q := by
  let H := futureCounts (fun A => D.count A ∘ Y)
  have hl (s) : H s ≤ l := iSup_le fun A => ((D.measurable A.1).comp hy.measurable).comap_le
  have hm : Antitone H := fun _ _ h => iSup_le fun A =>
    le_iSup_of_le ⟨A.val, fun p hp => lt_of_le_of_lt h (A.property p hp)⟩ le_rfl
  have hb (s) : H s ≤ aug Q (⨆ u : Ioi s, H u) := by
    simpa only [H,counts_comap] using no_buffer D hy s
  refine through_cuts (base (markPast D hy) hx) hl hm hb ?_ t
  intro r hr
  refine indep_of_indep_of_le (aug_indep (hi r hr))
    (past_below hx (fullArray D (.past r) ∘ Y) (iSup_le fun A => ?_)) (iSup_le fun A => ?_)
  · refine (mark_side D hy (.past r) A.1 ?_).comap_le
    intro p hp
    change (p.1:ℝ) ≤ (r:ℝ)
    exact (NNReal.coe_le_coe.mpr (A.2 p hp)).trans_eq
      (Real.coe_toNNReal _ (by exact_mod_cast hr))
  · refine (mark_side D hy (.future r) A.1 ?_).comap_le
    intro p hp
    change (r:ℝ) < (p.1:ℝ)
    rw [← Real.coe_toNNReal (r:ℝ) (by exact_mod_cast hr)]
    exact NNReal.coe_lt_coe.mpr (A.2 p hp)

def liftedPRM [Q.IsComplete] (hy : MeasurePreserving Y Q P)
    (hx : Measurable X) (hi : MarkCuts D Q X Y) : MarkedPRM a Q (markFil D hy hx) where
  N := D.N ∘ Y
  eval B hb := (D.eval B hb).comp hy.measurable
  count A := D.count A ∘ Y
  measurable A := (D.measurable A).comp hy.measurable
  version A := hy.quasiMeasurePreserving.ae (D.version A)
  law A := by rw [← Measure.map_map (D.measurable A) hy.measurable,hy.map_eq,D.law]
  disjoint := lift_disjoint D hy
  past t A ha := by
    apply Measurable.of_comap_le
    refine le_trans ?_ (le_usual (P := Q) (base (markPast D hy) hx) t)
    exact le_sup_of_le_left (le_iSup_of_le ⟨A,ha⟩ le_rfl)
  future := mark_future D hy hx hi

theorem exact_full [F.IsComplete P] [Q.IsComplete] (hy : MeasurePreserving Y Q P)
    (hx : Measurable X) (hi : MarkCuts D Q X Y) (c : Side) :
    fullArray D c ∘ Y =ᵐ[Q] fullArray (liftedPRM D hy hx hi) c := by
  let R := liftedPRM D hy hx hi
  have he (s t : ℝ≥0) (x y : ℝ) :
      boxValue D s t x y ∘ Y =ᵐ[Q] boxValue R s t x y := by
    let I := (exists_box D s t x y).choose
    have hI := (exists_box D s t x y).choose_spec.isIntegral
    have hu : IsIntegral R (fun _ => boxMark s t x y) (fun u => I u ∘ Y) := by
      intro T ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hI T ε hε)
        (fun _ => zero_le) (fun n => ?_)
      let S := {ω | ∃ u ≤ T, ε < |primitive a (D.N ω) (boxMark s t x y) n u - I u ω|}
      exact hy.measure_preimage_le S
    filter_upwards [hu.unique (exists_box R s t x y).choose_spec.isIntegral] with ω hω
    exact hω t
  filter_upwards [ae_all_iff.mpr (fun i : Sheet c => he (startQ i.1) (stopQ i.1)
    i.1.2.1 i.1.2.2)] with ω hw
  exact Prod.ext (funext hw) rfl

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    (B : ∀ n, MarkedPRM a (Pn n) (Fn n)) {j : ℕ → ℕ}
    (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)
    {Z : ∀ n, Ωn n → Vec d}

include hj in
theorem stable_driver_limit [F.IsComplete P]
    (hz : ∀ n, Measurable (Z n)) (ht : TightRV Pn Z)
    (hv : ∀ n t, Measurable[Fn n t] (view d t ∘ Z n)) :
    ∃ (φ : ℕ → ℕ) (q : ProbabilityMeasure (Ω × Vec d))
      (hy : MeasurePreserving (old q) (law q) P)
      (R : MarkedPRM a (law q) (markFil D hy (fields_meas q))),
      StrictMono φ ∧ R.N = D.N ∘ old q ∧ (∀ A, R.count A = D.count A ∘ old q) ∧
      (∀ c, fullArray D c ∘ old q =ᵐ[law q] fullArray R c) ∧
      Represents (law q) (fields q) (markFil D hy (fields_meas q)) ∧
      TendstoInDistribution
        (fun n ω => (Z (φ n) ω, stableFinite (B (φ n)) (hp (φ n)) .all ω)) atTop
        (fun ω => (fields q ω,fullArray R .all ω)) (fun n => Pn (φ n)) (law q) := by
  obtain ⟨hm,ht'⟩ := stable_noise_array_marginal D B hp hj .all
  obtain ⟨φ,q,hφ,hy,hl⟩ := joint_extension (fullArray_meas_filtered D .all)
    (fun n => stableFinite_meas (B n) (hp n) .all) hz ht hm ht'
  have hi : MarkCuts D (law q) (fields q) (old q) := by
    intro r hr
    exact cut_from_driver (A := fun n => stableFinite (B (φ n)) (hp (φ n)) .all)
      (Z := fun n => Z (φ n)) (Y := fullArray D .all ∘ old q) (X := fields q)
      (fun n => B (φ n)) r hr (cont_proj (.past r))
      (cont_proj (.future r)) (fun n => hv (φ n) _)
      (fun n => stable_side (B (φ n)) (hp (φ n)) (.past r))
      (fun n => stable_side (B (φ n)) (hp (φ n)) (.future r)) hl
  have he := exact_full D hy (fields_meas q) hi
  refine ⟨φ,q,hy,liftedPRM D hy (fields_meas q) hi,hφ,rfl,fun _ => rfl,he,
    represents _ _,?_⟩
  refine (hl.continuous_comp continuous_swap).congr (fun _ => .refl _ _) ?_
  filter_upwards [he .all] with ω hω
  exact Prod.ext rfl hω

end Group17.Noise
end
#print axioms Group17.Noise.mark_future
#print axioms Group17.Noise.exact_full
#print axioms Group17.Noise.stable_driver_limit

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology
noncomputable section
namespace Group17.Noise
open SHEClosed.Actual SHEClosed.Actual.Limit SheTheorem Stable
open Group17.StableArray SHEClosed.Actual.Tight PathSpace TopologicalSpace
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {k d : ℕ}


variable (W : WhiteNoise P F)

theorem value_law {ι : Type} [Fintype ι] (A : ι → NoiseSet) (w : ι → ℝ) :
    P.map (fun ω => ∑ i, w i * W.value (A i) ω) = gaussianReal 0 (sq (∑ i, w i • ind (A i))) := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨v,hv,hl⟩ := W.gaussian _ (A ∘ e.symm) (w ∘ e.symm)
  have hcov : (v:ℝ) = ‖∑ i, w i • ind (A i)‖^2 := by
    rw [hv,ind_cov]
    simp only [Function.comp_apply]
    rw [← e.symm.sum_comp (fun i => ∑ j, w i * w j *
      volume.real ((A i).carrier ∩ (A j).carrier))]
    exact Finset.sum_congr rfl fun i _ => e.symm.sum_comp (fun j =>
      w (e.symm i) * w j * volume.real ((A (e.symm i)).carrier ∩ (A j).carrier))
  rw [show v = sq (∑ i, w i • ind (A i)) from NNReal.eq hcov] at hl
  apply Eq.trans _ hl
  exact congrArg (fun f => P.map f) (funext fun ω =>
    (e.symm.sum_comp (fun i => w i * W.value (A i) ω)).symm)

theorem wLp (A : NoiseSet) : MemLp (W.value A) 2 P := by
  have h : P.map (W.value A) = gaussianReal 0 (sq (ind A)) := by
    simpa using value_law W (fun _ : Unit => A) (fun _ => 1)
  have he : MemLp id 2 (P.map (W.value A)) :=
    h.symm ▸ memLp_id_gaussianReal' _ (by norm_num)
  exact he.comp_of_map (W.measurable A).aemeasurable

def wL (A : NoiseSet) : RandomL P := (wLp W A).toLp _
def wPoint (A : NoiseSet) : PlaneL × RandomL P := (ind A,wL W A)
def wSpan (S : Set Block) := Submodule.span ℝ ((wPoint W ∘ band) '' S)

theorem wLaw {z : PlaneL × RandomL P} (hz : z ∈ Submodule.span ℝ (Set.range (wPoint W))) :
    P.map (⇑z.2) = gaussianReal 0 (sq z.1) := by
  classical
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hz
  obtain ⟨c,hc⟩ := hz
  rw [← hc,Finsupp.sum,← Finset.sum_coe_sort]
  simp only [Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst,wPoint]
  refine (Measure.map_congr ?_).trans
    (value_law W (fun i : c.support => i.val) (fun i => c i.val))
  filter_upwards [coe_lin (fun i : c.support => wL W i.val) (fun i => c i.val),
    ae_all_iff.mpr fun i : c.support => (wLp W i.val).coeFn_toLp] with ω he hh
  rw [he]
  exact Finset.sum_congr rfl fun i _ => congrArg (c i.val * ·) (hh i)

theorem span_bands {S : Set Block}
    (h : ∀ p ∈ S, Measurable[G] (fun ω => W.value (band p) ω))
    {z : PlaneL × RandomL P} (hz : z ∈ wSpan W S) :
    ∃ f : Ω → ℝ, Measurable[G] f ∧ ⇑z.2 =ᵐ[P] f := by
  unfold wSpan at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,hp,rfl⟩ := hx
    exact ⟨_,h p hp,(wLp W (band p)).coeFn_toLp⟩
  | zero => exact ⟨_,measurable_const (a:=(0:ℝ)),Lp.coeFn_zero _ _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf,he⟩ := hx
    obtain ⟨g,hg,hg'⟩ := hy
    exact ⟨_,hf.add hg,(Lp.coeFn_add _ _).trans (he.add hg')⟩
  | smul a x _ hx =>
    obtain ⟨f,hf,he⟩ := hx
    refine ⟨_,hf.const_mul a,(Lp.coeFn_smul a x.2).trans ?_⟩
    filter_upwards [he] with ω hw
    exact congrArg (a * ·) hw


/-- Approximation on the given white noise itself, also valid for a cut that
the set touches with no deterministic positive gap. -/
theorem value_observed (A : NoiseSet)
    (h : ∀ p ∈ withinTime A, Measurable[G] (W.value (band p))) :
    ∃ f, Measurable[G] f ∧ W.value A =ᵐ[P] f := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp (grid_dense A)
  have hx' (n : ℕ) : x n ∈ Submodule.map (LinearMap.fst ℝ PlaneL (RandomL P))
      (wSpan W (withinTime A)) := by
    unfold wSpan
    rw [Submodule.map_span,image_image]
    exact hx n
  choose z hz he using fun n => Submodule.mem_map.mp (hx' n)
  have ht' : Tendsto (fun n => (z n).1) atTop (𝓝 (ind A)) := ht.congr'
    (Eventually.of_forall fun n => (he n).symm)
  have hsub : wSpan W (withinTime A) ≤ Submodule.span ℝ (Set.range (wPoint W)) := by
    apply Submodule.span_mono
    rintro _ ⟨p,_,rfl⟩
    exact ⟨band p,rfl⟩
  have hd (n) : dist (z n).2 (wL W A) = dist (z n).1 (ind A) := by
    rw [dist_eq_norm,dist_eq_norm]
    exact graph_norm (z := z n - wPoint W A) (wLaw W (Submodule.sub_mem _
      (hsub (hz n)) (Submodule.subset_span (mem_range_self A))))
  have hc : Tendsto (fun n => (z n).2) atTop (𝓝 (wL W A)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [hd]
    exact tendsto_iff_dist_tendsto_zero.mp ht'
  choose f hf hf' using fun n => span_bands W h (hz n)
  obtain ⟨u,_,hu⟩ := (tendstoInMeasure_of_tendsto_Lp hc).exists_seq_tendsto_ae
  refine ⟨_,Measurable.limsup (fun i => hf (u i)),?_⟩
  filter_upwards [hu,ae_all_iff.mpr hf',(wLp W A).coeFn_toLp] with ω hw he' hv
  simp only [← he']
  exact hv.symm.trans hw.limsup_eq.symm

def sideSheet {c : Side} (p : Block)
    (h : Ioc (start p.val.1 p.val.2) (stop p.val.1 p.val.2) ⊆ times c) : Sheet c :=
  ⟨(tileSheet p.val.1 p.val.2 p.property).val,
    (tileSheet p.val.1 p.val.2 p.property).property.1,
    (tileSheet p.val.1 p.val.2 p.property).property.2.1,
    (tileSheet p.val.1 p.val.2 p.property).property.2.2.1,by
      simpa only [tileSheet,startQ,stopQ,edgeQ_eq,Limit.start,Limit.stop] using h⟩

lemma band_sheet {c : Side} (p : Block)
    (h : Ioc (start p.val.1 p.val.2) (stop p.val.1 p.val.2) ⊆ times c) :
    planeBox (sideSheet p h) = band p := by
  simp only [planeBox,Tight.band,NoiseSet.mk.injEq,sideSheet,tileSheet,startQ,stopQ,
    edgeQ_eq]
  change Ioc (start p.val.1 p.val.2:ℝ) (stop p.val.1 p.val.2:ℝ) ×ˢ
    Ioc (edge p.val.1 p.val.2.2) (edge p.val.1 (p.val.2.2+1)) = tile p.val.1 p.val.2
  rw [start_eq p.property,stop_eq p.property]
  rfl

lemma band_meas {c : Side} (p : Block)
    (h : Ioc (start p.val.1 p.val.2) (stop p.val.1 p.val.2) ⊆ times c) :
    Measurable[MeasurableSpace.comap (whiteArray W c) inferInstance] (W.value (band p)) := by
  have hm : Measurable[MeasurableSpace.comap (whiteArray W c) inferInstance]
      (whiteArray W c) := Measurable.of_comap_le le_rfl
  have he : W.value (band p) = fun ω => (Real.sqrt 2)⁻¹ * whiteArray W c ω (sideSheet p h) := by
    funext ω
    rw [whiteArray,band_sheet,inv_mul_cancel_left₀ (by positivity)]
  rw [he]
  exact measurable_const.mul ((measurable_pi_apply (sideSheet p h)).comp hm)

variable {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {Y : Λ → Ω} {X : Λ → Vec d}

omit [IsProbabilityMeasure Q] in
theorem value_lift (hy : MeasurePreserving Y Q P) (G : MeasurableSpace Ω) (A : NoiseSet)
    (h : ∀ p ∈ withinTime A, Measurable[G] (W.value (band p))) :
    Measurable[aug Q (G.comap Y)] (W.value A ∘ Y) := by
  let : MeasurableSpace Ω := m
  obtain ⟨f,hf,he⟩ := value_observed W A h
  exact aug_meas (hf.comp (Measurable.of_comap_le le_rfl : @Measurable Λ Ω (G.comap Y) G Y))
    (hy.quasiMeasurePreserving.ae he)

def whitePast (hy : MeasurePreserving Y Q P) : Filtration ℝ≥0 l where
  seq t := ⨆ A : {A : NoiseSet // ∀ p ∈ A.carrier, p.1 ≤ (t:ℝ)},
    MeasurableSpace.comap (W.value A.1 ∘ Y) inferInstance
  mono' _ _ h := iSup_le fun A => le_iSup_of_le
    ⟨A.1,fun p hp => (A.2 p hp).trans h⟩ le_rfl
  le' _ := iSup_le fun A => ((W.measurable A.1).comp hy.measurable).comap_le

abbrev whiteFil [Q.IsComplete] (hy : MeasurePreserving Y Q P) (hx : Measurable X) :=
  usual Q (base (whitePast W hy) hx)

def WhiteCuts (Q : Measure Λ) (X : Λ → Vec d) (Y : Λ → Ω) :=
  ∀ r : ℚ, 0 ≤ r → IndepFun
    (fun ω => (view d (r:ℝ).toNNReal (X ω), whiteArray W (.past r) (Y ω)))
    (whiteArray W (.future r) ∘ Y) Q

lemma white_no_buffer (hy : MeasurePreserving Y Q P) (t : ℝ≥0) :
    futureNoise (fun A => W.value A ∘ Y) t ≤
      aug Q (⨆ s : Ioi t, futureNoise (fun A => W.value A ∘ Y) s) := by
  have eq (s : ℝ≥0) : futureNoise (fun A => W.value A ∘ Y) s =
      (futureNoise W.value s).comap Y := by
    unfold futureNoise
    rw [MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
  refine iSup_le fun A => ?_
  simp_rw [eq,← MeasurableSpace.comap_iSup]
  apply Measurable.comap_le
  apply value_lift W hy
  intro p hp
  obtain ⟨b,hb,hb'⟩ := hp.1
  have hs : t < start p.val.1 p.val.2 := NNReal.coe_lt_coe.mp ((A.2 b hb).trans hb')
  apply Measurable.of_comap_le
  refine le_iSup_of_le ⟨_,hs⟩ (le_iSup_of_le ⟨band p,?_⟩ le_rfl)
  intro z hz
  rw [start_eq p.property]
  exact hz.1.1

theorem white_future [Q.IsComplete] (hy : MeasurePreserving Y Q P)
    (hx : Measurable X) (hi : WhiteCuts W Q X Y) (t : ℝ≥0) :
    Indep (whiteFil W hy hx t) (futureNoise (fun A => W.value A ∘ Y) t) Q := by
  let H := futureNoise (fun A => W.value A ∘ Y)
  have hl (s) : H s ≤ l := iSup_le fun A => ((W.measurable A.1).comp hy.measurable).comap_le
  have hm : Antitone H := fun _ _ h => iSup_le fun A =>
    le_iSup_of_le ⟨A.val,fun p hp => lt_of_le_of_lt h (A.property p hp)⟩ le_rfl
  refine through_cuts (base (whitePast W hy) hx) hl hm (white_no_buffer W hy) ?_ t
  intro r hr
  have he := Real.coe_toNNReal (r:ℝ) (by exact_mod_cast hr)
  refine indep_of_indep_of_le (aug_indep (hi r hr))
    (past_below hx (whiteArray W (.past r) ∘ Y) (iSup_le fun A => ?_)) (iSup_le fun A => ?_)
  · rw [← MeasurableSpace.comap_comp (f := whiteArray W (.past r)) (g := Y)]
    apply Measurable.comap_le
    apply value_lift W hy
    intro p hp
    obtain ⟨b,hb,hb'⟩ := hp.2
    apply band_meas
    intro z hz
    change (z:ℝ) ≤ (r:ℝ)
    exact (NNReal.coe_le_coe.mpr hz.2).trans (hb'.le.trans ((A.2 b hb).trans_eq he))
  · rw [← MeasurableSpace.comap_comp (f := whiteArray W (.future r)) (g := Y)]
    apply Measurable.comap_le
    apply value_lift W hy
    intro p hp
    obtain ⟨b,hb,hb'⟩ := hp.1
    apply band_meas
    intro z hz
    change (r:ℝ) < (z:ℝ)
    exact he.symm.trans_lt ((A.2 b hb).trans (hb'.trans (NNReal.coe_lt_coe.mpr hz.1)))

def liftedWhite [Q.IsComplete] (hy : MeasurePreserving Y Q P)
    (hx : Measurable X) (hi : WhiteCuts W Q X Y) : WhiteNoise Q (whiteFil W hy hx) where
  value A := W.value A ∘ Y
  measurable A := (W.measurable A).comp hy.measurable
  gaussian n A w := by
    obtain ⟨v,hv,hl⟩ := W.gaussian n A w
    refine ⟨v,hv,?_⟩
    have hm : Measurable (fun ω => ∑ i, w i * W.value (A i) ω) :=
      Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul (W.measurable _))
    change Q.map ((fun ω => ∑ i, w i * W.value (A i) ω) ∘ Y) = _
    rw [← Measure.map_map hm hy.measurable,hy.map_eq,hl]
  past t A ha := by
    apply Measurable.of_comap_le
    refine le_trans ?_ (le_usual (P := Q) (base (whitePast W hy) hx) t)
    exact le_sup_of_le_left (le_iSup_of_le ⟨A,ha⟩ le_rfl)
  future := white_future W hy hx hi

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    (B : ∀ n, MarkedPRM a (Pn n) (Fn n)) {j : ℕ → ℕ}
    (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)
    {Z : ∀ n, Ωn n → Vec d}

include hj in
theorem gaussian_driver_limit
    (hz : ∀ n, Measurable (Z n)) (ht : TightRV Pn Z)
    (hv : ∀ n t, Measurable[Fn n t] (view d t ∘ Z n)) :
    ∃ (φ : ℕ → ℕ) (q : ProbabilityMeasure (Ω × Vec d))
      (hy : MeasurePreserving (old q) (law q) P)
      (R : WhiteNoise (law q) (whiteFil W hy (fields_meas q))),
      StrictMono φ ∧ (∀ A, R.value A = W.value A ∘ old q) ∧
      (∀ c, whiteArray W c ∘ old q = whiteArray R c) ∧
      Represents (law q) (fields q) (whiteFil W hy (fields_meas q)) ∧
      TendstoInDistribution
        (fun n ω => (Z (φ n) ω, gaussianFinite (B (φ n)) (hp (φ n)) .all ω)) atTop
        (fun ω => (fields q ω,whiteArray R .all ω)) (fun n => Pn (φ n)) (law q) := by
  obtain ⟨hm,ht'⟩ := gaussian_noise_array_marginal W B hp hj .all
  obtain ⟨φ,q,hφ,hy,hl⟩ := joint_extension (whiteArray_meas W .all)
    (fun n => gaussianFinite_meas (B n) (hp n) .all) hz ht hm ht'
  have hi : WhiteCuts W (law q) (fields q) (old q) := by
    intro r hr
    exact cut_from_driver (A := fun n => gaussianFinite (B (φ n)) (hp (φ n)) .all)
      (Z := fun n => Z (φ n)) (Y := whiteArray W .all ∘ old q) (X := fields q)
      (fun n => B (φ n)) r hr (cont_white (.past r))
      (cont_white (.future r)) (fun n => hv (φ n) _)
      (fun n => gaussian_side (B (φ n)) (hp (φ n)) (.past r))
      (fun n => gaussian_side (B (φ n)) (hp (φ n)) (.future r)) hl
  exact ⟨φ,q,hy,liftedWhite W hy (fields_meas q) hi,hφ,fun _ => rfl,fun _ => rfl,
    represents _ _,hl.continuous_comp continuous_swap⟩

end Group17.Noise
end
#print axioms Group17.Noise.value_observed
#print axioms Group17.Noise.white_no_buffer
#print axioms Group17.Noise.white_future
#print axioms Group17.Noise.gaussian_driver_limit

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology
noncomputable section
namespace Group17.Noise
open SHEClosed.Actual SHEClosed.Actual.Limit SheTheorem Stable
open Group17.StableArray SHEClosed.Actual.Tight PathSpace TopologicalSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {k d : ℕ}

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    (B : ∀ n, MarkedPRM a (Pn n) (Fn n)) {j : ℕ → ℕ}
    (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)
    {b₀ γ : ℕ → ℝ} (μ : ℕ → Fin d → FiniteMeasure ℝ)
    (b : ∀ n, Scheme (b₀ n)) (h : ∀ n, Admissible (b₀ n) (γ n))


include hj in
theorem stable_scheme_driver_limit [F.IsComplete P] (D : MarkedPRM a P F)
    (ht : TightRV Pn (fun n => vectorAt (B n) (truncated a (hp n)) (μ n) (b n) (hp n) (h n))) :
    ∃ (φ : ℕ → ℕ) (q : ProbabilityMeasure (Ω × Vec d))
      (hy : MeasurePreserving (old q) (law q) P)
      (R : MarkedPRM a (law q) (markFil D hy (fields_meas q))),
      StrictMono φ ∧ R.N = D.N ∘ old q ∧ (∀ A, R.count A = D.count A ∘ old q) ∧
      (∀ c, fullArray D c ∘ old q =ᵐ[law q] fullArray R c) ∧
      Represents (law q) (fields q) (markFil D hy (fields_meas q)) ∧
      TendstoInDistribution
        (fun n ω => (vectorAt (B (φ n)) (truncated a (hp (φ n))) (μ (φ n)) (b (φ n)) (hp (φ n)) (h (φ n)) ω, stableFinite (B (φ n)) (hp (φ n)) .all ω)) atTop
        (fun ω => (fields q ω,fullArray R .all ω)) (fun n => Pn (φ n)) (law q) :=
  stable_driver_limit D B hp hj
    (fun n => vector_meas (B n) (truncated a (hp n)) (μ n) (b n) (hp n) (h n)) ht
    (fun n => vector_past (B n) (truncated a (hp n)) (μ n) (b n) (hp n) (h n))

include hj in
theorem gaussian_scheme_driver_limit (W : WhiteNoise P F)
    (ht : TightRV Pn (fun n => vectorAt (B n) (atomic a (hp n)) (μ n) (b n) (hp n) (h n))) :
    ∃ (φ : ℕ → ℕ) (q : ProbabilityMeasure (Ω × Vec d))
      (hy : MeasurePreserving (old q) (law q) P)
      (R : WhiteNoise (law q) (whiteFil W hy (fields_meas q))),
      StrictMono φ ∧ (∀ A, R.value A = W.value A ∘ old q) ∧
      (∀ c, whiteArray W c ∘ old q = whiteArray R c) ∧
      Represents (law q) (fields q) (whiteFil W hy (fields_meas q)) ∧
      TendstoInDistribution
        (fun n ω => (vectorAt (B (φ n)) (atomic a (hp (φ n))) (μ (φ n)) (b (φ n)) (hp (φ n)) (h (φ n)) ω, gaussianFinite (B (φ n)) (hp (φ n)) .all ω)) atTop
        (fun ω => (fields q ω,whiteArray R .all ω)) (fun n => Pn (φ n)) (law q) :=
  gaussian_driver_limit W B hp hj
    (fun n => vector_meas (B n) (atomic a (hp n)) (μ n) (b n) (hp n) (h n)) ht
    (fun n => vector_past (B n) (atomic a (hp n)) (μ n) (b n) (hp n) (h n))


def mixed {c : Side} {ι : Type} (p : ι → Sheet c ⊕ Address c) (x : Data c) (i : ι) :=
  Sum.elim x.1 x.2 (p i)

lemma mixed_cont {c : Side} {ι : Type} (p : ι → Sheet c ⊕ Address c) :
    Continuous (mixed p) := by
  apply continuous_pi
  intro i
  unfold mixed
  cases p i with
  | inl j => exact (continuous_apply j).comp continuous_fst
  | inr j => exact (continuous_apply j).comp continuous_snd

include hj in
theorem stable_mixed_fdd [F.IsComplete P] (D : MarkedPRM a P F)
    {c : Side} (p : Fin d → Sheet c ⊕ Address c) :
    TendstoInDistribution (fun n => mixed p ∘ stableFinite (B n) (hp n) c) atTop
      (mixed p ∘ fullArray D c) Pn P :=
  (stable_noise_array_marginal D B hp hj c).1.continuous_comp (mixed_cont p)

include hj in
theorem gaussian_fdd (W : WhiteNoise P F) {c : Side} (p : Fin d → Sheet c) :
    TendstoInDistribution (fun n ω i => gaussianFinite (B n) (hp n) c ω (p i)) atTop
      (fun ω i => whiteArray W c ω (p i)) Pn P :=
  (gaussian_noise_array_marginal W B hp hj c).1.continuous_comp
    (show Continuous (fun x : Sheet c → ℝ => fun i => x (p i)) from
      continuous_pi fun i => continuous_apply (p i))

end Group17.Noise
end
#print axioms Group17.Noise.stable_mixed_fdd
#print axioms Group17.Noise.gaussian_fdd
#print axioms Group17.Noise.stable_scheme_driver_limit
#print axioms Group17.Noise.gaussian_scheme_driver_limit

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology
noncomputable section
namespace Group17.Noise
open SHEClosed.Actual SHEClosed.Actual.Limit SheTheorem Stable
open Group17.StableArray SHEClosed.Actual.Tight PathSpace TopologicalSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {k d : ℕ}

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    (B : ∀ n, MarkedPRM a (Pn n) (Fn n)) {j : ℕ → ℕ}
    (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)
    [∀ n, (Fn n).IsRightContinuous] (hj₂ : ∀ n, 2 ≤ j n)
    {γ : ℝ} (μ : Fin d → FiniteMeasure ℝ)


include hj hj₂ in
theorem stable_fixed_driver [F.IsComplete P] (D : MarkedPRM a P F) (b : Scheme a.val) (h : Admissible a.val γ) :
    ∃ (φ : ℕ → ℕ) (q : ProbabilityMeasure (Ω × Vec d))
      (hy : MeasurePreserving (old q) (law q) P)
      (R : MarkedPRM a (law q) (markFil D hy (fields_meas q))),
      StrictMono φ ∧ R.N = D.N ∘ old q ∧ (∀ A, R.count A = D.count A ∘ old q) ∧
      (∀ c, fullArray D c ∘ old q =ᵐ[law q] fullArray R c) ∧
      Represents (law q) (fields q) (markFil D hy (fields_meas q)) ∧
      TendstoInDistribution
        (fun n ω => (vectorAt (B (φ n)) (truncated a (hp (φ n))) μ b (hp (φ n)) h ω, stableFinite (B (φ n)) (hp (φ n)) .all ω)) atTop
        (fun ω => (fields q ω,fullArray R .all ω)) (fun n => Pn (φ n)) (law q) := by
  refine stable_scheme_driver_limit B hp hj (fun _ => μ) (fun _ => b) (fun _ => h) D ?_
  exact tight_countable fun i => tight_E B (fun n => truncated a (hp n)) (μ i) b hp h hj₂
    (C := BridgeScale.C a) (BridgeScale.C_lt_top a).ne (fun n => truncated_scale a (hp n))

include hj hj₂ in
theorem gaussian_fixed_driver (W : WhiteNoise P F) (b : Scheme 2) (h : Admissible 2 γ) :
    ∃ (φ : ℕ → ℕ) (q : ProbabilityMeasure (Ω × Vec d))
      (hy : MeasurePreserving (old q) (law q) P)
      (R : WhiteNoise (law q) (whiteFil W hy (fields_meas q))),
      StrictMono φ ∧ (∀ A, R.value A = W.value A ∘ old q) ∧
      (∀ c, whiteArray W c ∘ old q = whiteArray R c) ∧
      Represents (law q) (fields q) (whiteFil W hy (fields_meas q)) ∧
      TendstoInDistribution
        (fun n ω => (vectorAt (B (φ n)) (atomic a (hp (φ n))) μ b (hp (φ n)) h ω, gaussianFinite (B (φ n)) (hp (φ n)) .all ω)) atTop
        (fun ω => (fields q ω,whiteArray R .all ω)) (fun n => Pn (φ n)) (law q) := by
  refine gaussian_scheme_driver_limit B hp hj (fun _ => μ) (fun _ => b) (fun _ => h) W ?_
  exact tight_countable fun i => tight_E B (fun n => atomic a (hp n)) (μ i) b hp h hj₂
    (C := 2) (by norm_num) (fun n => atomic_scale a (hp n))

end Group17.Noise
end
#print axioms Group17.Noise.stable_fixed_driver
#print axioms Group17.Noise.gaussian_fixed_driver

/- Handoff type witnesses for both tasks. -/
#check Group17.Noise.stable_noise_array_marginal
#check Group17.Noise.gaussian_noise_array_marginal
#check Group17.Noise.stable_scheme_driver_limit
#check Group17.Noise.gaussian_scheme_driver_limit
#check Group17.Noise.stable_driver_limit
#check Group17.Noise.gaussian_driver_limit
#check Group17.Noise.stable_mixed_fdd
#check Group17.Noise.gaussian_fdd
#check Group17.Noise.stable_fixed_driver
#check Group17.Noise.gaussian_fixed_driver
#check Group17.Noise.base_exact
#check Group17.Noise.represents
#check Group17.Noise.exact_full
#check Group17.Noise.value_observed
