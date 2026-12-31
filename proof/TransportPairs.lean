import WeakCoupling

/- Preserve both marginals and the exact price while moving between
pairs of finite measures and pairs of scalar test sequences. -/
open MeasureTheory Set Filter TopologicalSpace Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

noncomputable def paired (Q : Measure ((X × X) × (X × X))) (J : Measure (X × X)) : Prop :=
  Q.fst = J ∧ Q.snd = J.fst.prod J.snd

theorem pairedMap {Q : Measure ((X × X) × (X × X))} {J : Measure (X × X)}
    [IsProbabilityMeasure J] (h : paired Q J) {f : X → Y} (mf : Measurable f) :
    paired (Q.map (Prod.map (Prod.map f f) (Prod.map f f))) (J.map (Prod.map f f)) := by
  let m := Prod.map f f
  have hM : Measurable m := mf.prodMap mf
  have e : (J.map m).fst = J.fst.map f := by
    rw [Measure.fst,Measure.fst,Measure.map_map measurable_fst hM,Measure.map_map mf measurable_fst]
    rfl
  have g : (J.map m).snd = J.snd.map f := by
    rw [Measure.snd,Measure.snd,Measure.map_map measurable_snd hM,Measure.map_map mf measurable_snd]
    rfl
  change paired (Q.map (Prod.map m m)) (J.map m)
  constructor
  · rw [← h.1,Measure.fst,Measure.fst,Measure.map_map measurable_fst (hM.prodMap hM),
      Measure.map_map hM measurable_fst]
    rfl
  · rw [e,g,Measure.map_prod_map _ _ mf mf,← h.2,Measure.snd,Measure.snd,
      Measure.map_map measurable_snd (hM.prodMap hM),Measure.map_map hM measurable_snd]
    rfl

theorem pairedGood {Q : Measure ((X × X) × (X × X))} {J : Measure (X × X)}
    [IsProbabilityMeasure J] (h : paired Q J) {S : Set X} (ms : MeasurableSet S)
    (good : ∀ᵐ z ∂J, z.1 ∈ S ∧ z.2 ∈ S) :
    ∀ᵐ z ∂Q, (z.1.1 ∈ S ∧ z.1.2 ∈ S) ∧ (z.2.1 ∈ S ∧ z.2.2 ∈ S) := by
  have k : ∀ᵐ z ∂Q.fst, z.1 ∈ S ∧ z.2 ∈ S := by rw [h.1]; exact good
  have l : ∀ᵐ z ∂J.fst, z ∈ S := (ae_map_iff measurable_fst.aemeasurable ms).mpr
    (good.mono fun _ a => a.1)
  have r : ∀ᵐ z ∂J.snd, z ∈ S := (ae_map_iff measurable_snd.aemeasurable ms).mpr
    (good.mono fun _ a => a.2)
  have a : ∀ᵐ z ∂Q.snd, z.1 ∈ S ∧ z.2 ∈ S := by
    rw [h.2]
    exact (Measure.quasiMeasurePreserving_fst.ae l).and (Measure.quasiMeasurePreserving_snd.ae r)
  exact (ae_of_ae_map measurable_fst.aemeasurable k).and (ae_of_ae_map measurable_snd.aemeasurable a)

local notation "FM" => FiniteMeasure ℝ
local notation "Code" => (ℕ → ℝ)
local notation "Pair" => (FM × FM)
local notation "Codes" => (Code × Code)

noncomputable def trialPair := Prod.map trial trial

theorem trialPairMeas : Measurable trialPair := trialMeas.prodMap trialMeas

noncomputable def trialLaw (J : ProbabilityMeasure Pair) := J.map trialPair

noncomputable def fullCoupling (J : ProbabilityMeasure Pair) (x y : ℝ) : Prop :=
  ∃ Q : ProbabilityMeasure (Pair × Pair), paired (Q : Measure (Pair × Pair)) (J : Measure Pair) ∧
    priceAt (Q : Measure (Pair × Pair)) (fun z => z.1.1) (fun z => z.2.1) x ∧
    priceAt (Q : Measure (Pair × Pair)) (fun z => z.1.2) (fun z => z.2.2) y

noncomputable def trialCoupling (J : ProbabilityMeasure Codes) (x y : ℝ) : Prop :=
  ∃ Q : ProbabilityMeasure (Codes × Codes), paired (Q : Measure (Codes × Codes)) (J : Measure Codes) ∧
    (∫⁻ z, coordGap z.1.1 z.2.1 ∂(Q : Measure (Codes × Codes))) ≤ ENNReal.ofReal x ∧
    (∫⁻ z, coordGap z.1.2 z.2.2 ∂(Q : Measure (Codes × Codes))) ≤ ENNReal.ofReal y

noncomputable def regularJoint (J : ProbabilityMeasure Pair) : Prop :=
  ∀ᵐ z ∂(J : Measure Pair), z.1 ∈ Shift.regularMeasures ∧ z.2 ∈ Shift.regularMeasures

variable {J : ProbabilityMeasure Pair} {x y : ℝ}

theorem priceIntegral {P : Measure X} {U V : X → FM} (mu : Measurable U) (mv : Measurable V)
    (hx : 0 ≤ x) : priceAt P U V x ↔
      (∫⁻ z, ENNReal.ofReal (spliceCost (U z) (V z)) ∂P) ≤ ENNReal.ofReal x := by
  have pos : 0 ≤ᵐ[P] fun z => spliceCost (U z) (V z) :=
    ae_of_all _ fun _ => heatMomentNonneg _ _
  constructor
  · rintro ⟨i,e⟩
    rw [← ofReal_integral_eq_lintegral_ofReal i pos]
    exact ENNReal.ofReal_le_ofReal e
  · intro h
    have i : Integrable (fun z => spliceCost (U z) (V z)) P :=
      ⟨(spliceMeas mu mv).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal pos).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal i pos] at h
    exact ⟨i,(ENNReal.ofReal_le_ofReal_iff hx).mp h⟩

theorem trialForward (g : regularJoint J) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : fullCoupling J x y) : trialCoupling (trialLaw J) x y := by
  obtain ⟨Q,q,l,r⟩ := h
  let m := Prod.map trialPair trialPair
  have mm : Measurable m := trialPairMeas.prodMap trialPairMeas
  have a := pairedGood q Shift.measurable_regularMeasures g
  refine ⟨Q.map m,pairedMap q trialMeas,?_,?_⟩
  · erw [ProbabilityMeasure.toMeasure_map,
      lintegral_map (coordMeas.comp (measurable_fst.fst.prodMk measurable_snd.fst)) mm]
    exact (lintegral_congr_ae (a.mono fun z hz => coordExact hz.1.1 hz.2.1)).trans_le
      ((priceIntegral measurable_fst.fst measurable_snd.fst hx).mp l)
  · erw [ProbabilityMeasure.toMeasure_map,
      lintegral_map (coordMeas.comp (measurable_fst.snd.prodMk measurable_snd.snd)) mm]
    exact (lintegral_congr_ae (a.mono fun z hz => coordExact hz.1.2 hz.2.2)).trans_le
      ((priceIntegral measurable_fst.snd measurable_snd.snd hy).mp r)


theorem trialBackward (g : regularJoint J) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : trialCoupling (trialLaw J) x y) : fullCoupling J x y := by
  obtain ⟨Q,q,l,r⟩ := h
  obtain ⟨out,mo,eo⟩ := recoverTrial
  let S := {z : Code | out z ∈ Shift.regularMeasures ∧ trial (out z) = z}
  have ms : MeasurableSet S := (mo Shift.measurable_regularMeasures).inter
    (measurableSet_eq_fun (trialMeas.comp mo) measurable_id)
  have good : ∀ᵐ z ∂(trialLaw J : Measure Codes), z.1 ∈ S ∧ z.2 ∈ S := by
    rw [trialLaw,ProbabilityMeasure.toMeasure_map]
    refine (ae_map_iff trialPairMeas.aemeasurable (ms.prod ms)).mpr ?_
    have ok (ν) (hv : ν ∈ Shift.regularMeasures) : trial ν ∈ S := by
      change out (trial ν) ∈ _ ∧ trial (out (trial ν)) = _
      rw [eo ν hv]
      exact ⟨hv,rfl⟩
    exact g.mono fun z hz => ⟨ok _ hz.1,ok _ hz.2⟩
  have a := pairedGood q ms good
  let f := Prod.map out out
  let m := Prod.map f f
  have mf : Measurable f := mo.prodMap mo
  have mm : Measurable m := mf.prodMap mf
  have e : (trialLaw J : Measure Codes).map f = (J : Measure Pair) := by
    rw [trialLaw,ProbabilityMeasure.toMeasure_map,Measure.map_map mf trialPairMeas]
    refine (Measure.map_congr (g.mono fun z hz => show f (trialPair z) = id z from ?_)).trans
      Measure.map_id
    exact Prod.ext (eo _ hz.1) (eo _ hz.2)
  have read (u v : Code) (hu : u ∈ S) (hv : v ∈ S) :
      ENNReal.ofReal (spliceCost (out u) (out v)) = coordGap u v := by
    rw [← coordExact hu.1 hv.1,hu.2,hv.2]
  refine ⟨Q.map m,?_,?_,?_⟩
  · rw [← e]
    exact pairedMap q mo
  · rw [priceIntegral measurable_fst.fst measurable_snd.fst hx,ProbabilityMeasure.toMeasure_map]
    erw [lintegral_map (spliceMeas measurable_fst.fst measurable_snd.fst).ennreal_ofReal mm]
    exact (lintegral_congr_ae (a.mono fun z hz => read _ _ hz.1.1 hz.2.1)).trans_le l
  · rw [priceIntegral measurable_fst.snd measurable_snd.snd hy,ProbabilityMeasure.toMeasure_map]
    erw [lintegral_map (spliceMeas measurable_fst.snd measurable_snd.snd).ennreal_ofReal mm]
    exact (lintegral_congr_ae (a.mono fun z hz => read _ _ hz.1.2 hz.2.2)).trans_le r

theorem jointLimit {A : ℕ → ProbabilityMeasure Codes} {B : ProbabilityMeasure Codes}
    (h : Tendsto A atTop (𝓝 B)) (all : ∀ n, trialCoupling (A n) x y) :
    trialCoupling B x y := by
  choose Q q l r using fun n => show ∃ Q : ProbabilityMeasure (Codes × Codes),
      paired (Q : Measure (Codes × Codes)) (A n : Measure Codes) ∧
      (∫⁻ z, coordGap z.1.1 z.2.1 ∂(Q : Measure (Codes × Codes))) ≤ ENNReal.ofReal x ∧
      (∫⁻ z, coordGap z.1.2 z.2.2 ∂(Q : Measure (Codes × Codes))) ≤ ENNReal.ofReal y from all n
  let independent (J : ProbabilityMeasure Codes) := (J.map Prod.fst).prod (J.map Prod.snd)
  have hi : Continuous independent :=
    ProbabilityMeasure.continuous_prod.comp
      ((ProbabilityMeasure.continuous_map continuous_fst).prodMk
        (ProbabilityMeasure.continuous_map continuous_snd))
  have lq : (fun n => (Q n).map Prod.fst) = A := funext fun n => Subtype.ext (q n).1
  have rq : (fun n => (Q n).map Prod.snd) = independent ∘ A :=
    funext fun n => Subtype.ext (q n).2
  obtain ⟨W,wl,wr,φ,_,ht⟩ := couplingTight Q (L:=B) (R:=independent B)
    (lq.symm ▸ h) (by rw [rq]; exact (hi.tendsto B).comp h)
  refine ⟨W,⟨congrArg Subtype.val wl,congrArg Subtype.val wr⟩,?_,?_⟩
  · exact coordLower ht continuous_fst.fst continuous_snd.fst fun n => l (φ n)
  exact coordLower ht continuous_fst.snd continuous_snd.snd fun n => r (φ n)

theorem fullLimit {A : ℕ → ProbabilityMeasure Pair}
    (ga : ∀ n, regularJoint (A n)) (gj : regularJoint J) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Tendsto (trialLaw ∘ A) atTop (𝓝 (trialLaw J)))
    (all : ∀ n, fullCoupling (A n) x y) : fullCoupling J x y :=
  trialBackward gj hx hy (jointLimit h fun n => trialForward (ga n) hx hy (all n))

end CriticalGeometry
