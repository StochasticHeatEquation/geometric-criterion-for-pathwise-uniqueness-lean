import Unified.Theory11.ExternalMarkCode14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal NNReal
namespace SHEG14.Marking
variable {S Ω V : Type*} [mS : MeasurableSpace S] {G H : MeasurableSpace Ω} [m : MeasurableSpace Ω] {K L : MeasurableSpace V} [v : MeasurableSpace V]
  {P : Measure Ω} {Q : Measure V} {μ : Measure S}

variable {Z : Type*} [MeasurableSpace Z]
  {A : Set Ω} {B : Set V}

theorem density_map {X : Ω → Z} {r : Z → ℝ≥0∞} (hx : Measurable X) (hr : Measurable r) :
    (P.withDensity (r ∘ X)).map X = (P.map X).withDensity r := by
  ext s hs
  rw [Measure.map_apply hx hs,withDensity_apply _ (hx hs),withDensity_apply _ hs,
    ← lintegral_indicator hs,lintegral_map (hr.indicator hs) hx,← lintegral_indicator (hx hs)]
  exact lintegral_congr_ae (ae_of_all _ fun _ => indicator_comp_right X)

theorem past_factor [IsProbabilityMeasure P] (g : G ≤ m) (h : H ≤ m)
    (ind : Indep G H P) (ha : MeasurableSet[G] A) {C : Set Ω} (hc : MeasurableSet[H] C)
    {f : Ω → ℝ≥0∞} (hf : Measurable[G] f) :
    P.withDensity f (A ∩ C) = P.withDensity f A * P C := by
  have he : (P.restrict C).map (A.indicator f) = P C • P.map (A.indicator f) := by
    ext s hs
    have hm := hf.indicator ha
    have hm' := hm.mono g le_rfl
    rw [Measure.map_apply hm' hs,Measure.restrict_apply (hm' hs),
      smul_apply,smul_eq_mul,Measure.map_apply hm' hs,mul_comm]
    exact (Indep_iff G H P).mp ind _ _ (hm hs) hc
  have hh := congrArg (fun η : Measure ℝ≥0∞ => ∫⁻ z, z ∂η) he
  have hm := (hf.indicator ha).mono g le_rfl
  rw [lintegral_map (show Measurable (fun x : ℝ≥0∞ => x) from measurable_id) hm,lintegral_smul_measure,lintegral_map (show Measurable (fun x : ℝ≥0∞ => x) from measurable_id) hm] at hh
  simp only [lintegral_indicator (g _ ha),Measure.restrict_restrict (g _ ha)] at hh
  rw [withDensity_apply _ ((g _ ha).inter (h _ hc)),withDensity_apply _ (g _ ha),mul_comm]
  exact hh

theorem past_density [IsProbabilityMeasure P] {I : Type*} {X : Ω → I → ℕ}
    {u v' : (I → ℕ) → I → ℕ} (hx : Measurable X) (hu : Measurable u)
    (g : G ≤ m) (h : H ≤ m) (ind : Indep G H P)
    (hp : Measurable[G] (u ∘ X)) (hq : Measurable[H] (v' ∘ X))
    (split : ∀ i, ∀ᵐ ω ∂P, X ω i = u (X ω) i + v' (X ω) i)
    (ha : MeasurableSet[G] A) :
    ∃ r : (I → ℕ) → ℝ≥0∞, Measurable r ∧
      (P.restrict A).map X = (P.map X).withDensity (r ∘ u) := by
  let p := u ∘ X
  let q := v' ∘ X
  have hpm : Measurable p := hp.mono g le_rfl
  have hqm : Measurable q := hq.mono h le_rfl
  let r := ((P.restrict A).map p).rnDeriv (P.map p)
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  let R := P.withDensity (r ∘ p)
  have hpR : R.map p = (P.restrict A).map p := by
    unfold R
    rw [density_map hpm hr]
    exact Measure.withDensity_rnDeriv_eq _ _ ((Measure.absolutelyContinuous_of_le
      Measure.restrict_le_self).map hpm)
  have hfin : IsFiniteMeasure R := by
    constructor
    rw [← preimage_univ (f:=p),← Measure.map_apply hpm .univ,hpR]
    exact measure_lt_top _ _
  have he : (P.restrict A).map (fun ω => (p ω,q ω)) = R.map (fun ω => (p ω,q ω)) := by
    apply Measure.ext_prod
    intro B C hb hc
    have hyp := congrArg (fun η : Measure (I → ℕ) => η B) hpR
    rw [Measure.map_apply hpm hb,Measure.map_apply hpm hb,Measure.restrict_apply (hpm hb)] at hyp
    rw [Measure.map_apply (hpm.prodMk hqm) (hb.prod hc),
      Measure.map_apply (hpm.prodMk hqm) (hb.prod hc),
      Measure.restrict_apply ((hpm.prodMk hqm) (hb.prod hc))]
    change P ((p ⁻¹' B ∩ q ⁻¹' C) ∩ A) = R (p ⁻¹' B ∩ q ⁻¹' C)
    rw [inter_right_comm,(Indep_iff _ _ _).mp ind _ _ ((hp hb).inter ha) (hq hc),
      ← hyp,past_factor g h ind (hp hb) (hq hc) (hr.comp hp)]
  let add : (I → ℕ) × (I → ℕ) → I → ℕ := fun z i => z.1 i + z.2 i
  have hadd : Measurable add := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)
  have e := congrArg (fun η => Measure.map add η) he
  rw [Measure.map_map hadd (hpm.prodMk hqm),Measure.map_map hadd (hpm.prodMk hqm)] at e
  refine ⟨r,hr,?_⟩
  rw [← density_map hx (hr.comp hu)]
  exact (coord_congr hx (hadd.comp (hpm.prodMk hqm)) (fun i => ae_restrict_of_ae
    (split i))).trans (e.trans (coord_congr hx (hadd.comp (hpm.prodMk hqm))
      (fun i => (withDensity_absolutelyContinuous P (r ∘ p)).ae_le (split i))).symm)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → Z} {Y : V → Z} {κ : Kernel Z V} [IsMarkovKernel κ]

def join (P : Measure Ω) (hx : Measurable X) (κ : Kernel Z V) :=
  P ⊗ₘ (κ.comap X hx)

instance join_prob (P : Measure Ω) [IsProbabilityMeasure P] (hx : Measurable X)
    (κ : Kernel Z V) [IsMarkovKernel κ] : IsProbabilityMeasure (join P hx κ) := by
  unfold join
  infer_instance

theorem join_map (hx : Measurable X) :
    (join P hx κ).map (fun z => (X z.1,z.2)) = P.map X ⊗ₘ κ := by
  apply Measure.ext_prod
  intro A B ha hb
  rw [Measure.map_apply (show Measurable (fun z : Ω × V => (X z.1,z.2)) from (hx.comp measurable_fst).prodMk measurable_snd) (ha.prod hb)]
  change (P ⊗ₘ (κ.comap X hx)) ((X ⁻¹' A) ×ˢ B) = _
  rw [Measure.compProd_apply_prod (hx ha) hb,Measure.compProd_apply_prod ha hb,
    Measure.restrict_map hx ha,lintegral_map (κ.measurable_coe hb) hx]
  rfl

omit [IsProbabilityMeasure Q] in
theorem join_snd (hx : Measurable X) (hy : Measurable Y)
    (hjoint : P.map X ⊗ₘ κ = Q.map (fun v => (Y v,v))) :
    (join P hx κ).map Prod.snd = Q := by
  have e := congrArg (fun M => Measure.map Prod.snd M) ((join_map (P:=P) hx).trans hjoint)
  rw [Measure.map_map measurable_snd (show Measurable (fun z : Ω × V => (X z.1,z.2)) from (hx.comp measurable_fst).prodMk measurable_snd),
    Measure.map_map measurable_snd (show Measurable (fun v => (Y v,v)) from hy.prodMk measurable_id)] at e
  exact e.trans (Measure.map_id (μ:=Q))

omit [IsProbabilityMeasure Q] in
theorem join_weight (hx : Measurable X) (hy : Measurable Y)
    (hjoint : P.map X ⊗ₘ κ = Q.map (fun v => (Y v,v)))
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    {r : Z → ℝ≥0∞} (hr : Measurable r)
    (he : (P.restrict A).map X = (P.map X).withDensity r) :
    join P hx κ (A ×ˢ B) = Q.withDensity (r ∘ Y) B := by
  let f : Z × V → ℝ≥0∞ := fun p => r p.1 * B.indicator (fun _ => 1) p.2
  have hf : Measurable f :=
    (hr.comp measurable_fst).mul ((measurable_const.indicator hb).comp measurable_snd)
  have hh := congrArg (fun M => ∫⁻ z, f z ∂M) hjoint
  rw [Measure.lintegral_compProd hf,lintegral_map hf (show Measurable (fun v => (Y v,v)) from hy.prodMk measurable_id)] at hh
  simp only [f,lintegral_const_mul _ (measurable_const.indicator hb),
    lintegral_indicator_const hb,one_mul] at hh
  rw [join,Measure.compProd_apply_prod ha hb,withDensity_apply _ hb,← lintegral_indicator hb]
  change (∫⁻ ω, κ (X ω) B ∂P.restrict A) = _
  rw [← lintegral_map (κ.measurable_coe hb) hx,he,
    lintegral_withDensity_eq_lintegral_mul _ hr (κ.measurable_coe hb)]
  refine hh.trans (lintegral_congr_ae (ae_of_all _ fun v => ?_))
  by_cases hv : v ∈ B <;> simp [hv]

theorem join_indep {I : Type*} {X : Ω → I → ℕ} {Y : V → I → ℕ}
    {κ : Kernel (I → ℕ) V} [IsMarkovKernel κ]
    {u w : (I → ℕ) → I → ℕ} (hx : Measurable[m] X) (hy : Measurable[v] Y)
    (hjoint : P.map X ⊗ₘ κ = Q.map (fun v => (Y v,v)))
    (hu : Measurable u)
    (g : G ≤ m) (h : H ≤ m) (k : K ≤ v) (l : L ≤ v)
    (ind : Indep G H P) (ref : Indep K L Q)
    (hp : Measurable[G] (u ∘ X)) (hq : Measurable[H] (w ∘ X))
    (hp' : Measurable[K] (u ∘ Y))
    (split : ∀ i, ∀ᵐ ω ∂P, X ω i = u (X ω) i + w (X ω) i) :
    Indep (G.prod K) (L.comap Prod.snd) (join P hx κ) := by
  have h1 : G.prod K ≤ m.prod v := MeasurableSpace.prod_mono g k
  have h2 : L.comap (Prod.snd : Ω × V → V) ≤ m.prod v :=
    (show Measurable[m.prod v,L] Prod.snd from measurable_snd.mono le_rfl l).comap_le
  apply IndepSets.indep h1 h2 (@isPiSystem_prod Ω V G K) (@isPiSystem_measurableSet _ (L.comap Prod.snd))
    (@generateFrom_prod Ω V G K).symm (@generateFrom_measurableSet _ (L.comap Prod.snd)).symm
  rw [IndepSets_iff]
  rintro _ _ ⟨A,ha,B,hb,rfl⟩ ⟨C,hc,rfl⟩
  obtain ⟨r,hr,he⟩ := past_density hx hu g h ind hp hq split ha
  have hbc : (A ×ˢ B) ∩ Prod.snd ⁻¹' C = A ×ˢ (B ∩ C) := by ext z; simp [and_assoc]
  rw [hbc,join_weight hx hy hjoint (g _ ha) ((k _ hb).inter (l _ hc)) (hr.comp hu) he,
    join_weight hx hy hjoint (g _ ha) (k _ hb) (hr.comp hu) he,
    ← Measure.map_apply (show Measurable[m.prod v,v] Prod.snd from measurable_snd) (l _ hc),
    join_snd hx hy hjoint]
  exact past_factor k l ref hb hc (hr.comp hp')

theorem join_same [CountablyGenerated S] [SigmaFinite μ]
    {c : W μ → Ω → ℕ} {d : W μ → V → ℕ} {N : Ω → Measure S} {M : V → Measure S}
    {κ : Kernel (Codes μ) V} [IsMarkovKernel κ]
    (hx : Measurable (code c)) (hy : Measurable (code d))
    (hjoint : P.map (code c) ⊗ₘ κ = Q.map (fun v => (code d v,v)))
    (hn : ∀ A, ∀ᵐ ω ∂P, N ω A.val = (c A ω : ℝ≥0∞))
    (hm : ∀ A, ∀ᵐ ω ∂Q, M ω A.val = (d A ω : ℝ≥0∞)) :
    (fun z => N z.1) =ᵐ[join P hx κ] (fun z => M z.2) := by
  apply simultaneous (μ:=μ) (c:=fun A z => c A z.1)
  intro A
  have ho : (join P hx κ).map Prod.fst = P := Measure.fst_compProd _ _
  have hr := join_snd hx hy hjoint
  have hp := ae_of_ae_map (μ:=join P hx κ) measurable_fst.aemeasurable
    (p:=fun ω => N ω A.val = (c A ω : ℝ≥0∞)) (ho.symm ▸ hn A)
  have hq := ae_of_ae_map (μ:=join P hx κ) measurable_snd.aemeasurable
    (p:=fun ω => M ω A.val = (d A ω : ℝ≥0∞)) (hr.symm ▸ hm A)
  have he : ∀ᵐ z ∂join P hx κ, code c z.1 A = code d z.2 A := by
    have h : Measurable (fun z : Ω × V => (code c z.1,z.2)) :=
      (hx.comp measurable_fst).prodMk measurable_snd
    apply ae_of_ae_map h.aemeasurable (p:=fun z => z.1 A = code d z.2 A)
    rw [join_map hx,hjoint]
    have h' : Measurable (fun v => (code d v,v)) := hy.prodMk measurable_id
    rw [ae_map_iff (p:=fun z => z.1 A = code d z.2 A) h'.aemeasurable (measurableSet_eq_fun
      ((measurable_pi_apply A).comp measurable_fst)
      ((measurable_pi_apply A).comp (hy.comp measurable_snd)))]
    exact ae_of_all _ fun _ => rfl
  filter_upwards [hp,hq,he] with z h1 h2 h3
  exact ⟨h1,h2.trans (congrArg Nat.cast h3.symm)⟩

end SHEG14.Marking
