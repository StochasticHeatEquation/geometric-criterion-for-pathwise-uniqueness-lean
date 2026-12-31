import Unified.TailStable
import Unified.ClockTail

/-!
Exact reconstruction on a fixed time side of the original marked PRM.
The two sigma fields below use the SAME ideal of ambient P-null events.
No change of driver, outcome space, or time origin is made.
-/
open MeasureTheory MeasurableSpace Set Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Group17.StableArray
open Unified.Stable

inductive Side
  | all
  | past (r : ℚ)
  | future (r : ℚ)

def times : Side → Set ℝ≥0
  | .all => univ
  | .past r => {t | (t : ℝ) ≤ (r : ℝ)}
  | .future r => {t | (r : ℝ) < (t : ℝ)}

def region (c : Side) : Set Point := times c ×ˢ univ ×ˢ Ioi (0 : ℝ)

lemma times_meas (c : Side) : MeasurableSet (times c) := by
  cases c with
  | all => exact MeasurableSet.univ
  | past r => exact measurableSet_le NNReal.continuous_coe.measurable measurable_const
  | future r => exact measurableSet_lt measurable_const NNReal.continuous_coe.measurable

lemma region_meas (c : Side) : MeasurableSet (region c) :=
  (times_meas c).prod (MeasurableSet.univ.prod measurableSet_Ioi)

abbrev Q3 := ℚ × ℚ × ℚ
abbrev R3 := ℝ × ℝ × ℝ

def rect (l u : Q3) : Set Point :=
  (NNReal.toReal ⁻¹' Ioc (l.1 : ℝ) (u.1 : ℝ)) ×ˢ
    Ioc (l.2.1 : ℝ) (u.2.1 : ℝ) ×ˢ Ioc (l.2.2 : ℝ) (u.2.2 : ℝ)

lemma rect_meas (l u : Q3) : MeasurableSet (rect l u) :=
  (NNReal.continuous_coe.measurable measurableSet_Ioc).prod
    (measurableSet_Ioc.prod measurableSet_Ioc)

def Valid (c : Side) (l u : Q3) : Prop :=
  0 ≤ l.1 ∧ 0 < l.2.2 ∧ l.1 < u.1 ∧ l.2.1 < u.2.1 ∧ l.2.2 < u.2.2 ∧
  rect l u ⊆ region c

abbrev Address (c : Side) := {p : Q3 × Q3 // Valid c p.1 p.2}
abbrev BorelAddress (c : Side) := {s : Set Point // MeasurableSet s ∧ s ⊆ region c}

lemma rect_finite (a : Index) (l u : Q3) (he : 0 < l.2.2) : intensity a (rect l u) ≠ ∞ := by
  have ht : (volume : Measure ℝ).comap NNReal.toReal
      (NNReal.toReal ⁻¹' Ioc (l.1 : ℝ) (u.1 : ℝ)) < ∞ := by
    refine (Measure.comap_apply_le _ _
      (NNReal.continuous_coe.measurable measurableSet_Ioc).nullMeasurableSet).trans_lt ?_
    refine lt_of_le_of_lt (measure_mono (image_preimage_subset _ _)) ?_
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hz : marks a (Ioc (l.2.2 : ℝ) (u.2.2 : ℝ)) < ∞ := by
    apply lt_of_le_of_lt (measure_mono Ioc_subset_Ioi_self)
    rw [marks_above a (by exact_mod_cast he)]
    exact ENNReal.ofReal_lt_top
  rw [rect,intensity_rectangle,Real.volume_Ioc]
  exact (ENNReal.mul_lt_top ht (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz)).ne

def asWindow (a : Index) {c : Side} (i : Address c) : Window a :=
  ⟨rect i.1.1 i.1.2,rect_meas _ _,rect_finite a _ _ i.property.2.1⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F)

@[instance_reducible] def nulls (P : Measure Ω) : MeasurableSpace Ω := generateFrom {s : Set Ω | P s = 0}

@[instance_reducible] def evaluations (c : Side) : MeasurableSpace Ω :=
  (⨆ A : BorelAddress c, MeasurableSpace.comap (fun ω => D.N ω A.val) inferInstance) ⊔ nulls P

@[instance_reducible] def rationals (c : Side) : MeasurableSpace Ω :=
  (⨆ i : Address c, MeasurableSpace.comap (fun ω => D.N ω (rect i.1.1 i.1.2)) inferInstance) ⊔
    nulls P

def countArray (c : Side) (ω : Ω) (i : Address c) : ℝ := D.count (asWindow a i) ω

@[instance_reducible] def arrayField (c : Side) : MeasurableSpace Ω :=
  MeasurableSpace.comap (countArray D c) inferInstance ⊔ nulls P

omit [IsProbabilityMeasure P] in
lemma null_meas {G : MeasurableSpace Ω} (hg : @nulls Ω m P ≤ G) {s : Set Ω} (h : P s = 0) :
    MeasurableSet[G] s := hg s (measurableSet_generateFrom h)

omit [IsProbabilityMeasure P] in
lemma meas_congr {G : MeasurableSpace Ω} (hg : @nulls Ω m P ≤ G)
    {E : Type*} [MeasurableSpace E] {f g : Ω → E}
    (hf : Measurable[G] f) (he : f =ᵐ[P] g) : Measurable[G] g := by
  intro s hs
  have h : (f ⁻¹' s) =ᵐ[P] (g ⁻¹' s) := by
    filter_upwards [he] with ω hω
    simp only [mem_preimage,hω]
  rw [← symmDiff_symmDiff_cancel_left (f ⁻¹' s) (g ⁻¹' s)]
  exact (hf hs).symmDiff (null_meas (m := m) hg ((measure_symmDiff_eq_zero_iff (μ := P)).mpr h))

lemma eval_meas {c : Side} {A : Set Point} (hm : MeasurableSet A) (hs : A ⊆ region c) :
    Measurable[evaluations D c] (fun ω => D.N ω A) :=
  measurable_iff_comap_le.mpr (le_sup_of_le_left
    (le_iSup (fun B : BorelAddress c => MeasurableSpace.comap
      (fun ω => D.N ω B.val) inferInstance) ⟨A,hm,hs⟩))

lemma rat_meas {c : Side} (i : Address c) :
    Measurable[rationals D c] (fun ω => D.N ω (rect i.1.1 i.1.2)) :=
  measurable_iff_comap_le.mpr (le_sup_of_le_left
    (le_iSup (fun j : Address c => MeasurableSpace.comap
      (fun ω => D.N ω (rect j.1.1 j.1.2)) inferInstance) i))

lemma rat_rect {c : Side} {l u : Q3} (ht : 0 ≤ l.1) (hz : 0 < l.2.2)
    (hs : rect l u ⊆ region c) :
    Measurable[rationals D c] (fun ω => D.N ω (rect l u)) := by
  by_cases h : (rect l u).Nonempty
  · obtain ⟨p,hp⟩ := h
    have h1 : (l.1 : ℝ) < u.1 := lt_of_lt_of_le hp.1.1 hp.1.2
    have h2 : (l.2.1 : ℝ) < u.2.1 := lt_of_lt_of_le hp.2.1.1 hp.2.1.2
    have h3 : (l.2.2 : ℝ) < u.2.2 := lt_of_lt_of_le hp.2.2.1 hp.2.2.2
    exact rat_meas D (c := c) ⟨(l,u),ht,hz,by exact_mod_cast h1,by exact_mod_cast h2,
      by exact_mod_cast h3,hs⟩
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

theorem rationals_le (c : Side) : rationals D c ≤ evaluations D c :=
  sup_le (iSup_le fun i => (eval_meas D (rect_meas _ _) i.property.2.2.2.2.2).comap_le)
    le_sup_right

/- The orthant argument follows Unified.Couple.JumpBoxes, now on the
pullback pi-system. This avoids taking the full-history array as input. -/
private def embed (p : Point) : R3 := (p.1,p.2)
private def cells := ⋃ q : ℚ, {Iic (q : ℝ)}
private def orthants := image2 (· ×ˢ ·) cells (image2 (· ×ˢ ·) cells cells)
private def base := preimage embed '' orthants

private lemma base_pi : IsPiSystem base :=
  (Real.isPiSystem_Iic_rat.prod
    (Real.isPiSystem_Iic_rat.prod Real.isPiSystem_Iic_rat)).comap embed

private lemma base_gen : (inferInstance : MeasurableSpace Point) = generateFrom base := by
  have span : IsCountablySpanning cells := by
    refine ⟨fun n => Iic ((n:ℚ):ℝ),fun n => mem_iUnion.mpr ⟨n,rfl⟩,
      eq_univ_of_forall fun x => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n,by simpa using hn.le⟩
  have hc : generateFrom cells = (inferInstance : MeasurableSpace ℝ) :=
    (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat).symm
  have ho : generateFrom orthants = (inferInstance : MeasurableSpace R3) :=
    generateFrom_eq_prod hc (generateFrom_eq_prod hc hc span span)
      span (span.prod span)
  rw [base,← comap_generateFrom,ho]
  have he : Measurable embed := measurable_fst.coe_nnreal_real.prodMk measurable_snd
  refine le_antisymm ?_ he.comap_le
  let back : R3 → Point := fun z => (z.1.toNNReal,z.2)
  have hb : Measurable back := measurable_fst.real_toNNReal.prodMk measurable_snd
  have hid : back ∘ embed = id := by
    funext p
    simp [Function.comp,back,embed]
  have h := MeasurableSpace.comap_mono (g := embed) hb.comap_le
  rwa [comap_comp,hid,MeasurableSpace.comap_id] at h

private def left : Side → ℚ
  | .all | .past _ => 0
  | .future r => max 0 r
private def right (n : ℕ) : Side → ℚ
  | .all | .future _ => n
  | .past r => min n r

private def lo (c : Side) (n : ℕ) : Q3 := (left c,-(n:ℚ),((n:ℚ)+1)⁻¹)
private def hi (c : Side) (n : ℕ) : Q3 := (right n c,n,n)
private def win (c : Side) (n : ℕ) := rect (lo c n) (hi c n)

private lemma lo_time (c : Side) (n : ℕ) : 0 ≤ (lo c n).1 := by
  cases c <;> simp [lo,left]
private lemma lo_mark (c : Side) (n : ℕ) : 0 < (lo c n).2.2 := by
  change 0 < ((n:ℚ)+1)⁻¹
  positivity

private lemma mem_win (c : Side) (n : ℕ) (p : Point) :
    p ∈ win c n ↔ p.1 ∈ times c ∧ 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ n ∧
      -(n : ℝ) < p.2.1 ∧ p.2.1 ≤ n ∧ ((n:ℝ)+1)⁻¹ < p.2.2 ∧ p.2.2 ≤ n := by
  cases c <;>
    simp only [win,rect,lo,hi,times,left,right,mem_prod,mem_preimage,mem_Ioc,
      mem_univ,mem_ofPred_eq,Rat.cast_min,Rat.cast_max,Rat.cast_natCast,Rat.cast_neg,
      Rat.cast_zero,Rat.cast_inv,Rat.cast_add,Rat.cast_one,le_min_iff,max_lt_iff] <;> tauto

private lemma win_sub (c : Side) (n : ℕ) : win c n ⊆ region c := by
  intro p hp
  obtain ⟨ht,_,_,_,_,hz,_⟩ := (mem_win c n p).mp hp
  exact ⟨ht,mem_univ _,lt_trans (by positivity) hz⟩

private lemma win_mono (c : Side) : Monotone (win c) := by
  intro n k hn p hp
  have h : (n : ℝ) ≤ k := by exact_mod_cast hn
  obtain ⟨ht,h₁,h₂,h₃,h₄,h₅,h₆⟩ := (mem_win c n p).mp hp
  exact (mem_win c k p).mpr ⟨ht,h₁,h₂.trans h,lt_of_le_of_lt (neg_le_neg h) h₃,
    h₄.trans h,lt_of_le_of_lt (inv_anti₀ (by positivity) (add_le_add_left h 1)) h₅,h₆.trans h⟩

private lemma win_cover (c : Side) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂D.N ω, p ∈ region c → p ∈ ⋃ n, win c n := by
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [hz] with ω hω
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hω] with p hp h
  have ht : 0 < p.1 := lt_of_le_of_ne bot_le (Ne.symm hp)
  have hm : 0 < p.2.2 := h.2.2
  obtain ⟨n,hn⟩ := exists_nat_gt (max (p.1:ℝ) (max |p.2.1| (max p.2.2 p.2.2⁻¹)))
  simp only [max_lt_iff,abs_lt] at hn
  exact mem_iUnion.mpr ⟨n,(mem_win c n p).mpr ⟨h.1,by exact_mod_cast ht,hn.1.le,
    hn.2.1.1,hn.2.1.2.le,(inv_lt_comm₀ (by positivity) hm).mpr
      (hn.2.2.2.trans (lt_add_one _)),hn.2.2.1.le⟩⟩

private lemma local_eval (c : Side) (n : ℕ) (A : Set Point) (hA : MeasurableSet A) :
    Measurable[rationals D c] (fun ω => ((D.N ω).restrict (win c n)) A) := by
  have hw : MeasurableSet (win c n) := rect_meas _ _
  induction A,hA using MeasurableSpace.induction_on_inter base_gen base_pi with
  | empty => simp
  | basic S hS =>
    obtain ⟨_,⟨T,hT,U,⟨V,hV,W,hW,rfl⟩,rfl⟩,rfl⟩ := hS
    obtain ⟨t,ht⟩ := mem_iUnion.mp hT
    obtain ⟨x,hx⟩ := mem_iUnion.mp hV
    obtain ⟨z,hz⟩ := mem_iUnion.mp hW
    rw [mem_singleton_iff.mp ht,mem_singleton_iff.mp hx,mem_singleton_iff.mp hz]
    let B := embed ⁻¹' (Iic (t:ℝ) ×ˢ Iic (x:ℝ) ×ˢ Iic (z:ℝ))
    have he : Measurable embed := measurable_fst.coe_nnreal_real.prodMk measurable_snd
    have mb : MeasurableSet B := he (measurableSet_Iic.prod
      (measurableSet_Iic.prod measurableSet_Iic))
    let u : Q3 := (min (right n c) t,min (n:ℚ) x,min (n:ℚ) z)
    have hcut : B ∩ win c n = rect (lo c n) u := by
      ext p
      simp only [win,B,embed,rect,hi,u,mem_inter_iff,mem_preimage,mem_prod,
        mem_Iic,mem_Ioc,Rat.cast_min,le_min_iff]
      tauto
    change Measurable[rationals D c] (fun ω => ((D.N ω).restrict (win c n)) B)
    simp only [Measure.restrict_apply mb,hcut]
    apply rat_rect D (lo_time c n) (lo_mark c n)
    rw [← hcut]
    exact inter_subset_right.trans (win_sub c n)
  | compl S hS ih =>
    have hwin := rat_rect D (lo_time c n) (lo_mark c n) (win_sub c n)
    apply meas_congr (P := P) le_sup_right (hwin.sub ih)
    let w : Window a := ⟨win c n,hw,rect_finite a _ _ (lo_mark c n)⟩
    filter_upwards [D.version w] with ω hω
    have hf : IsFiniteMeasure ((D.N ω).restrict (win c n)) := by
      constructor
      rw [Measure.restrict_apply .univ,univ_inter]
      exact lt_of_eq_of_lt hω (ENNReal.natCast_lt_top _)
    rw [measure_compl hS (measure_ne_top _ _), Measure.restrict_apply .univ,univ_inter]
    rfl
  | iUnion s hd hm ih =>
    have he (ω) := measure_iUnion (μ := (D.N ω).restrict (win c n)) hd hm
    simp_rw [he]
    let := rationals D c
    exact Measurable.tsum ih

theorem eval_of_rat {c : Side} {A : Set Point} (hm : MeasurableSet A) (hs : A ⊆ region c) :
    Measurable[rationals D c] (fun ω => D.N ω A) := by
  have h : Measurable[rationals D c] (fun ω => ⨆ n, D.N ω (A ∩ win c n)) := by
    have hh := fun n => local_eval D c n A hm
    simp only [Measure.restrict_apply hm] at hh
    let := rationals D c
    exact Measurable.iSup hh
  apply meas_congr (P := P) le_sup_right h
  filter_upwards [win_cover D c] with ω hω
  have mon : Monotone (fun n => A ∩ win c n) :=
    fun _ _ hnk => inter_subset_inter_right _ (win_mono c hnk)
  rw [← mon.measure_iUnion,← inter_iUnion]
  exact measure_congr (hω.mono fun p hp => ⟨fun h => h.1,fun h => ⟨h,hp (hs h)⟩⟩)

theorem evaluations_eq_rationals (c : Side) : evaluations D c = rationals D c :=
  le_antisymm (sup_le (iSup_le fun i => (eval_of_rat D i.property.1 i.property.2).comap_le)
    le_sup_right) (rationals_le D c)

/-- The array uses the original finite-intensity count versions. The values of
those versions on P-null events need not agree with the raw evaluations. -/
theorem window_count {c : Side} (W : Window a) (h : ∀ p ∈ W.carrier, p.1 ∈ times c) :
    Measurable[evaluations D c] (D.count W) := by
  have hh := eval_meas D (W.measurable.inter (region_meas c)) inter_subset_right
  have he : (fun ω => D.N ω (W.carrier ∩ region c)) =ᵐ[P]
      (fun n : ℕ => (n:ℝ≥0∞)) ∘ D.count W := by
    filter_upwards [D.positive_marks,D.version W] with ω hω hv
    refine Eq.trans (measure_congr ?_) hv
    filter_upwards [hω] with p hp
    exact ⟨fun m => m.1,fun m => ⟨m,h p m,mem_univ _,hp⟩⟩
  have hm := meas_congr (P := P) le_sup_right hh he
  let := evaluations D c
  exact ((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).measurableEmbedding
    Nat.cast_injective).measurable_comp_iff.mp hm

theorem countArray_meas (c : Side) : Measurable (countArray D c) :=
  measurable_pi_iff.mpr fun _ =>
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (D.measurable _)

theorem countArray_meas_eval (c : Side) : Measurable[evaluations D c] (countArray D c) := by
  have hc (i : Address c) := window_count D (c := c) (asWindow a i)
    (fun p hp => (i.property.2.2.2.2.2 hp).1)
  let := evaluations D c
  exact measurable_pi_iff.mpr fun i =>
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hc i)

theorem evaluations_eq_arrayField (c : Side) : evaluations D c = arrayField D c := by
  refine le_antisymm ?_ (sup_le (countArray_meas_eval D c).comap_le le_sup_right)
  rw [evaluations_eq_rationals D c]
  refine sup_le (iSup_le fun i => measurable_iff_comap_le.mp ?_) le_sup_right
  have hcode : Measurable[arrayField D c] (countArray D c) := Measurable.of_comap_le le_sup_left
  have hc : Measurable[arrayField D c] (D.count (asWindow a i)) := by
    let := arrayField D c
    exact ((measurable_of_countable (fun n : ℕ => (n:ℝ))).measurableEmbedding
      Nat.cast_injective).measurable_comp_iff.mp ((measurable_pi_apply i).comp hcode)
  exact meas_congr (P := P) le_sup_right
    ((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp hc)
    ((D.version (asWindow a i)).mono fun _ h => h.symm)

theorem restricted_meas {c : Side} {B : Set Point} (hb : MeasurableSet B) :
    Measurable[evaluations D c] (fun ω => (D.N ω).restrict (B ∩ region c)) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [Measure.restrict_apply hA]
  exact eval_meas D (hA.inter (hb.inter (region_meas c))) (fun _ h => h.2.2)

theorem primitive_meas {c : Side} {H : Point → ℝ} (hm : Measurable H)
    (hpos : ∀ p, 0 ≤ H p) (hout : ∀ p ∉ region c, H p = 0) (n : ℕ) (t : ℝ≥0) :
    Measurable[evaluations D c] (fun ω => primitive a (D.N ω) H n t) := by
  let B := (exhaustion a n).carrier ∩ {p : Point | p.1 ≤ t}
  have hb : MeasurableSet B := (exhaustion a n).measurable.inter
    (measurableSet_le measurable_fst measurable_const)
  let G (p : Point) := clipMark n (H p)
  have hg : Measurable G := by unfold G clipMark; fun_prop
  have hg' : (region c).indicator G = G := by
    ext p
    by_cases h : p ∈ region c
    · exact indicator_of_mem h _
    · simp [indicator_of_notMem h,G,clipMark,hout p h]
  have he (ω) : (∫ p in B, G p ∂D.N ω) =
      (∫⁻ p in B ∩ region c, ENNReal.ofReal (G p) ∂D.N ω).toReal := by
    rw [← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun p => clipMark_nonneg n (hpos p)) hg.aestronglyMeasurable,
      ← setIntegral_indicator (region_meas c),hg']
  have hm' : Measurable[evaluations D c] (fun ω => ∫ p in B, G p ∂D.N ω) := by
    simp_rw [he]
    exact ((Measure.measurable_lintegral hg.ennreal_ofReal).comp
      (restricted_meas D (c := c) hb)).ennreal_toReal
  exact hm'.sub measurable_const

omit [IsProbabilityMeasure P] in
private lemma meas_limit {G : MeasurableSpace Ω} (hg : @nulls Ω m P ≤ G)
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ n, Measurable[G] (f n))
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) : Measurable[G] g := by
  let A := {ω | Tendsto (fun n => f n ω) atTop (𝓝 (g ω))}
  have ha : MeasurableSet[G] A := by
    rw [← compl_compl A]
    exact (null_meas (m := m) (P := P) hg (ae_iff.mp hl)).compl
  have ht : Tendsto (fun n => A.indicator (f n)) atTop (𝓝 (A.indicator g)) := by
    refine tendsto_pi_nhds.mpr fun ω => ?_
    by_cases hw : ω ∈ A
    · simp only [indicator_of_mem hw]
      exact hw
    · simp only [indicator_of_notMem hw]
      exact tendsto_const_nhds
  apply meas_congr (m := m) (P := P) hg (measurable_of_tendsto_metrizable' _ (fun n => (hf n).indicator ha) ht)
  filter_upwards [hl] with ω hw
  exact indicator_of_mem (show ω ∈ A from hw) _

/-- Any UCP version of the original deterministic integral is measurable
on its own side, without any usual-conditions hypothesis on F. -/
theorem integral_meas {c : Side} {H : Point → ℝ} (hm : Measurable H)
    (hpos : ∀ p, 0 ≤ H p) (hout : ∀ p ∉ region c, H p = 0)
    {I : ℝ≥0 → Ω → ℝ} (hi : IsIntegral D (fun _ => H) I) (t : ℝ≥0) :
    Measurable[evaluations D c] (I t) := by
  obtain ⟨j,_,hu⟩ := ucp_subsequence (P := P) (T := t)
    (f := fun n s ω => primitive a (D.N ω) H n s) (g := I) (hi t)
  refine meas_limit (P := P) le_sup_right (fun k => primitive_meas D hm hpos hout (j k) t) ?_
  filter_upwards [hu] with ω hω
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  filter_upwards [hω] with k hk
  rw [Real.dist_eq]
  exact hk t le_rfl

/-- Exactly z on (s,t] × (x,y] × (0,∞), zero elsewhere. -/
def boxMark (s t : ℝ≥0) (x y : ℝ) : Point → ℝ :=
  (Ioc s t ×ˢ Ioc x y ×ˢ Ioi (0:ℝ)).indicator (fun p => p.2.2)

theorem box_meas {c : Side} {s t : ℝ≥0} (hs : Ioc s t ⊆ times c) {x y : ℝ}
    {I : ℝ≥0 → Ω → ℝ} (hi : IsIntegral D (fun _ => boxMark s t x y) I) (v : ℝ≥0) :
    Measurable[evaluations D c] (I v) := by
  refine integral_meas D ?_ ?_ ?_ hi v
  · exact (measurable_snd.comp measurable_snd).indicator
      (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioi))
  · intro p
    unfold boxMark
    apply indicator_nonneg
    intro q h
    exact le_of_lt h.2.2
  · intro p hp
    unfold boxMark
    apply indicator_of_notMem
    exact fun h => hp ⟨hs h.1,mem_univ _,h.2.2⟩

private def amplitude (Ω : Type*) (x y : ℝ) (_ : Ω) (_ : ℝ≥0) : ℝ → ℝ :=
  (Ioc x y).indicator (fun _ => 1)

omit m in
private lemma clock_box (a : Index) (s t : ℝ≥0) (x y : ℝ) (ω : Ω) :
    amplitudeClock a (amplitude Ω x y) s t ω < ∞ := by
  have ht : (volume : Measure ℝ).comap NNReal.toReal (Ioc s t) < ∞ := by
    refine (Measure.comap_apply_le _ _ measurableSet_Ioc.nullMeasurableSet).trans_lt ?_
    apply lt_of_le_of_lt (b := (volume : Measure ℝ) (Ioc (s:ℝ) (t:ℝ)))
    · exact measure_mono (image_subset_iff.mpr fun _ h => h)
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hα := zero_lt_one.trans a.property.1
  have he (u : ℝ≥0) : (∫⁻ z, ‖amplitude Ω x y ω u z‖ₑ ^ a.val) = volume (Ioc x y) := by
    rw [← setLIntegral_one (μ := volume) (s := Ioc x y),
      ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro z
    by_cases h : z ∈ Ioc x y <;> simp [amplitude,h,ENNReal.zero_rpow_of_pos hα]
  unfold amplitudeClock
  simp_rw [he]
  rw [setLIntegral_const,Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht

/-- At a rational cut, these are the actual PRM future counts of Unified.Poisson
with the very same ambient augmentation as the evaluations. -/
theorem evaluations_future (r : ℚ) (hr : 0 ≤ r) :
    evaluations D (.future r) = futureCounts D.count (r:ℝ).toNNReal ⊔ nulls P := by
  have he (p : Point) : p.1 ∈ times (.future r) ↔ (r:ℝ).toNNReal < p.1 := by
    change (r:ℝ) < p.1 ↔ _
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by exact_mod_cast hr)]
  refine le_antisymm ?_ (sup_le (iSup_le fun W => (window_count D W.1
    (fun p h => (he p).mpr (W.2 p h))).comap_le) le_sup_right)
  rw [evaluations_eq_arrayField D]
  refine sup_le (le_sup_of_le_left (measurable_iff_comap_le.mp ?_)) le_sup_right
  have hc (i : Address (.future r)) :
      Measurable[futureCounts D.count (r:ℝ).toNNReal] (D.count (asWindow a i)) :=
    Measurable.of_comap_le (le_iSup
      (fun W : {W : Window a // ∀ p ∈ W.carrier, (r:ℝ).toNNReal < p.1} =>
        MeasurableSpace.comap (D.count W.val) inferInstance)
      ⟨asWindow a i, fun p hp => (he p).mp (i.property.2.2.2.2.2 hp).1⟩)
  let := futureCounts D.count (r:ℝ).toNNReal
  exact measurable_pi_iff.mpr fun i =>
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hc i)

theorem evaluations_past [F.IsComplete P] (r : ℚ) (hr : 0 ≤ r) :
    evaluations D (.past r) ≤ F (r:ℝ).toNNReal := by
  rw [evaluations_eq_arrayField D]
  refine sup_le (measurable_iff_comap_le.mp ?_) (generateFrom_le fun _ h =>
    Filtration.IsComplete.measurableSet_of_null (𝓕 := F) (μ := P) h _)
  have hc (i : Address (.past r)) :
      Measurable[F (r:ℝ).toNNReal] (D.count (asWindow a i)) := by
    apply D.past
    intro p hp
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (by exact_mod_cast hr)]
    exact (i.property.2.2.2.2.2 hp).1
  let := F (r:ℝ).toNNReal
  exact measurable_pi_iff.mpr fun i =>
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hc i)

/-- This right side is definitionally Unified.Couple.jumpInput. -/
theorem evaluations_all : evaluations D .all =
    (⨆ W : Window a, MeasurableSpace.comap (D.count W) inferInstance) ⊔ nulls P := by
  refine le_antisymm ?_ (sup_le (iSup_le fun W =>
    (window_count D (c := .all) W (fun _ _ => mem_univ _)).comap_le) le_sup_right)
  rw [evaluations_eq_arrayField D]
  refine sup_le (le_sup_of_le_left (measurable_iff_comap_le.mp ?_)) le_sup_right
  let counts := D.count
  let J := ⨆ W : Window a, MeasurableSpace.comap (counts W) inferInstance
  have hc (i : Address .all) : Measurable[J] (counts (asWindow a i)) :=
    Measurable.of_comap_le (le_iSup
      (fun W : Window a => MeasurableSpace.comap (counts W) inferInstance) (asWindow a i))
  let := J
  exact measurable_pi_iff.mpr fun i =>
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hc i)

/- The baseline existence proof additionally builds an adapted everywhere-cadlag
process. Here only the UCP class is needed. Keeping the limit on the good set
avoids imposing completeness of the filtration for reconstruction. -/
private theorem ucp_version {g : Ω × Point → ℝ} (hg : LocalCost a P g)
    (h : MarkedPredictable F g) :
    ∃ I : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, IsCadlag (fun t => I t ω)) ∧
      IsIntegral D (fun ω p => g (ω,p)) I := by
  let u := trunc (exhaustion a) Nat.cast g
  let M (n : ℕ) := D.value (u n)
  have hu : Approx a F g u := canonical h a
  have hx : Unified.BridgeLimit.CauchyUCP P M := D.value_cross hg hu hu
  obtain ⟨φ,hφ,hcau⟩ := Unified.BridgeLimit.extract hx
  let I (t : ℝ≥0) (ω : Ω) := limUnder atTop (fun n => M (φ n) t ω)
  have ht : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n => M (φ n) t ω) atTop (𝓝 (I t ω)) := by
    filter_upwards [hcau] with ω hw t
    obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete ((hw t).cauchySeq (mem_Iic.mpr le_rfl))
    unfold I
    rw [hl.limUnder_eq]
    exact hl
  refine ⟨I,?_,(D.canonical_iff g I).mp (Unified.BridgeLimit.of_subsequence hx hφ ht)⟩
  have hc (n) : ∀ᵐ ω ∂P, IsCadlag (fun t => M (φ n) t ω) := D.value_cadlag (hu.finite _)
  filter_upwards [ae_all_iff.mpr hc,hcau,ht] with ω hw hk hω
  exact Unified.BridgeLimit.cadlag_of_uniform (f := fun n t => M (φ n) t ω) hw
    (fun T => (hk T).tendstoUniformlyOn_of_tendsto fun t _ => hω t)

private theorem compensated_ucp {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hi : Compensated D g I) : IsIntegral D (fun ω p => g (ω,p)) I := by
  obtain ⟨f,v,rfl,h,k,hv,L,M,hc,he,hi⟩ := hi
  obtain ⟨J,hj,hm⟩ := ucp_version D L.cost_finite h
  have hn := hm.congr_path (cadlag_indistinguishable hj hc
    (fun t => (hm.localized_eq h L t).trans (he t).symm))
  have hy := (D.canonical_iff v _).mp (D.converges_one k hv)
  exact (Unified.Stable.IsIntegral.add (g := f) (f := v) hn hy L.cost_finite hv.localCost h k).congr_path
    (hi.mono fun _ hw t => (hw t).symm)

theorem compensated_box_meas {c : Side} {s t : ℝ≥0} (hs : Ioc s t ⊆ times c) {x y : ℝ}
    {I : ℝ≥0 → Ω → ℝ} (hi : Compensated D (fun z => boxMark s t x y z.2) I) (v : ℝ≥0) :
    Measurable[evaluations D c] (I v) :=
  box_meas D (c := c) (s := s) (t := t) hs (x := x) (y := y) (I := I)
    (compensated_ucp D (g := fun z => boxMark s t x y z.2) (I := I) hi) v

/- For a deterministic integrand the square part has deterministic energy.
Stopping it at n therefore gives L²(P × intensity) without any filtration
regularity. -/
private theorem deterministic_localization {H : Point → ℝ}
    (h : MarkedPredictable F (fun z => H z.2))
    (hf : ∀ n : ℕ, (∫⁻ p in {q : Point | q.1 ≤ (n:ℝ≥0)},
      ‖H p‖ₑ ^ 2 ∂intensity a) < ∞) :
    Nonempty (Unified.Stable.Localization a P F (fun z => H z.2)) := by
  refine ⟨⟨fun n _ => ((n : ℝ≥0) : WithTop ℝ≥0),fun n => isStoppingTime_const F n,?_,?_⟩⟩
  · intro n
    let f := stopped (fun _ : Ω => ((n:ℝ≥0) : WithTop ℝ≥0)) (fun z => H z.2)
    have hm : Measurable f := (h.stopped (isStoppingTime_const F n)).measurable
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    refine ⟨(hm.pow_const (2 : ℕ)).aestronglyMeasurable,?_⟩
    change (∫⁻ z, ‖f z ^ 2‖ₑ ∂P.prod (intensity a)) < ∞
    simp only [Real.eNorm_eq_ofReal_abs,abs_pow,ENNReal.ofReal_pow (abs_nonneg _)]
    simp only [← Real.eNorm_eq_ofReal_abs]
    rw [lintegral_prod _ (hm.eNorm.pow_const (2 : ℕ)).aemeasurable]
    let S := {q : Point | q.1 ≤ (n:ℝ≥0)}
    apply lt_of_le_of_lt (b := ∫⁻ _ω, (∫⁻ p in S, ‖H p‖ₑ ^ 2 ∂intensity a) ∂P)
    · apply lintegral_mono
      intro ω
      dsimp only
      rw [← lintegral_indicator (show MeasurableSet S from
        measurableSet_le measurable_fst measurable_const)]
      apply lintegral_mono
      intro p
      by_cases hq : (ω,p) ∈ untilSet (fun _ : Ω => ((n:ℝ≥0) : WithTop ℝ≥0))
      · have hp : p ∈ S := WithTop.coe_le_coe.mp hq.2
        simp only [f,stopped,indicator_of_mem hq,indicator_of_mem hp,le_refl]
      · simp only [f,stopped,indicator_of_notMem hq]
        simp
    · simpa [S] using hf n
  · intro T
    obtain ⟨n,hn⟩ := exists_nat_gt T
    exact ae_of_all _ fun _ => ⟨n,WithTop.coe_le_coe.mpr hn.le⟩

private theorem deterministic_exists {H : Point → ℝ}
    (h : MarkedPredictable F (fun z => H z.2))
    (hg : LocalCost a P (fun z => H z.2)) :
    ∃ I, Compensated D (fun z => H z.2) I := by
  let E := {p : Point | ‖H p‖ₑ ^ 2 ≤ ‖H p‖ₑ}
  let f := E.indicator H
  let v := Eᶜ.indicator H
  have he : MeasurableSet[F.predictable.prod inferInstance]
      {p : (ℝ≥0 × Ω) × ℝ × ℝ | (p.1.1,p.2) ∈ E} := by
    unfold MarkedPredictable at h
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurableSet_le (h.eNorm.pow_const 2) h.eNorm
  have hf : MarkedPredictable F (fun z => f z.2) := Measurable.indicator h he
  have hv : MarkedPredictable F (fun z => v z.2) := Measurable.indicator h he.compl
  have hl : LocalOne a P (fun z => v z.2) := by
    intro T
    filter_upwards [hg T] with ω hw
    refine lt_of_le_of_lt (lintegral_mono ?_) hw
    intro p
    by_cases hp : p ∈ E
    · simp [v,hp]
    · simp only [v,indicator_of_mem (mem_compl hp)]
      exact le_min (le_of_not_ge hp) le_rfl
  have hs (n : ℕ) : (∫⁻ p in {q : Point | q.1 ≤ (n:ℝ≥0)},
      ‖f p‖ₑ ^ 2 ∂intensity a) < ∞ := by
    obtain ⟨ω,hω⟩ := (hg n).exists
    refine lt_of_le_of_lt (lintegral_mono ?_) hω
    intro p
    by_cases hp : p ∈ E
    · simp only [f,indicator_of_mem hp]
      exact le_min le_rfl hp
    · simp [f,hp]
  obtain ⟨L⟩ := deterministic_localization (F := F) (a := a) (H := f) (P := P) hf hs
  obtain ⟨M,hc,hm⟩ := ucp_version D (g := fun z => f z.2) L.cost_finite hf
  refine ⟨M + D.value (fun z => v z.2),fun z => f z.2,fun z => v z.2,
    ?_,hf,hv,hl,L,M,hc,Unified.Stable.IsIntegral.localized_eq (g := fun z => f z.2) (D := D) (I := M) hm hf L,ae_of_all _ fun _ _ => rfl⟩
  funext z
  by_cases hz : z.2 ∈ E <;> simp [f,v,hz]

theorem exists_box (s t : ℝ≥0) (x y : ℝ) :
    ∃ I, Compensated D (fun z => boxMark s t x y z.2) I := by
  have hm : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => amplitude Ω x y p.1.2 p.1.1 p.2) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact (measurable_const.indicator measurableSet_Ioc).comp measurable_snd
  have he : markedSlice (amplitude Ω x y) s t univ =
      (fun z : Ω × Point => boxMark s t x y z.2) := by
    funext z
    simp only [markedSlice,univ_inter,amplitude,boxMark,indicator,mem_preimage,mem_prod,mem_Ioi]
    by_cases ht : z.2.1 ∈ Ioc s t <;> by_cases hx : z.2.2.1 ∈ Ioc x y <;>
      by_cases hz : 0 < z.2.2.2 <;> simp [ht,hx,hz,le_of_not_gt]
    exact hz.le
  apply deterministic_exists D (H := boxMark s t x y)
  · rw [← he]
    exact markedSlice_pred hm .univ s t
  · rw [← he]
    exact localCost_slice hm univ (ae_of_all _ (clock_box a s t x y))

/-- stable-array-reconstruction-proof. Arbitrary real endpoints include
all bounded rational boxes. Existence and measurability for every version
refer to the original compensated integral of this same D. -/
theorem stable_array_reconstruction (c : Side) :
    evaluations D c = rationals D c ∧
    evaluations D c = arrayField D c ∧
    ∀ (s t : ℝ≥0) (x y : ℝ), Ioc s t ⊆ times c →
      (∃ I, Compensated D (fun z => boxMark s t x y z.2) I) ∧
      ∀ I, Compensated D (fun z => boxMark s t x y z.2) I →
        ∀ v : ℝ≥0, Measurable[evaluations D c] (I v) :=
  ⟨evaluations_eq_rationals D c,evaluations_eq_arrayField D c,
    fun s t x y hs => ⟨exists_box D s t x y,fun I h =>
      compensated_box_meas D hs (x := x) (y := y) (I := I) h⟩⟩

end Group17.StableArray

#print axioms Group17.StableArray.stable_array_reconstruction
#print axioms Group17.StableArray.evaluations_eq_rationals
#print axioms Group17.StableArray.evaluations_eq_arrayField
#print axioms Group17.StableArray.evaluations_past
#print axioms Group17.StableArray.evaluations_future
#print axioms Group17.StableArray.evaluations_all
#print axioms Group17.StableArray.exists_box
#print axioms Group17.StableArray.compensated_box_meas
