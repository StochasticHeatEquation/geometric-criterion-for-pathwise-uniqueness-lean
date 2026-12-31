import Gluing

/- Lift the two retained marginals to full, independent replicas.
The only inputs on the retained states are independence, domination
and their ordinary heat means. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {S Y Z : Type*} [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure S} {Q : Measure Z} {A : S → Y} {D : S → FiniteMeasure ℝ}
    {T : Z → S} {B : Z → Y} {out : Y → FiniteMeasure ℝ} {s k x y : ℝ}

noncomputable def focus (s k x : ℝ) (ν : FiniteMeasure ℝ) := zoomState ν s k x

theorem focusMeas (s k x : ℝ) : Measurable (focus s k x) :=
  atRight (g:=fun ν => zoomState ν s k) (zoomJoint s k) x

noncomputable def wideAt (s k x : ℝ) (ν : FiniteMeasure ℝ) :=
  heatMoment (focus s k x ν) 128

theorem wideAtMeas (s k x : ℝ) : Measurable (wideAt s k x) :=
  (heatMomentMeas (by norm_num : (0:ℝ)<128)).comp (focusMeas s k x)

noncomputable def priceAt (Q : Measure Z) (U V : Z → FiniteMeasure ℝ) (d : ℝ) : Prop :=
  Integrable (fun z => spliceCost (U z) (V z)) Q ∧ (∫ z, spliceCost (U z) (V z) ∂Q) ≤ d

theorem retainedPrice (mA : Measurable A) (md : Measurable D) (mo : Measurable out)
    (le : ∀ᵐ w ∂P, (D w : Measure ℝ) ≤ out (A w))
    (i : Integrable (fun w => wideAt s k x (out (A w))) P)
    (mt : Measurable T) (mb : Measurable B)
    (same : Q.map T = P)
    (joint : Q.map (fun z => (D (T z),B z)) = P.map (fun w => (D w,A w))) :
    priceAt Q (fun z => focus s k x (out (A (T z)))) (fun z => focus s k x (out (B z)))
      (2*((∫ w, wideAt s k x (out (A w)) ∂P) - ∫ w, wideAt s k x (D w) ∂P)) := by
  let F := focus s k x
  have mf := focusMeas s k x
  have ma : Measurable (fun z => F (out (A (T z)))) := mf.comp (mo.comp (mA.comp mt))
  have mb' : Measurable (fun z => F (out (B z))) := mf.comp (mo.comp mb)
  have md' : Measurable (fun z => F (D (T z))) := mf.comp (md.comp mt)
  have e : Q.map B = P.map A := by
    rw [← Measure.snd_map_prodMk (md.comp mt) mb,← Measure.snd_map_prodMk md mA]
    exact congrArg Measure.snd joint
  have eq : Q.map (fun z => F (out (B z))) = Q.map (fun z => F (out (A (T z)))) := by
    have w : Q.map (A ∘ T) = P.map A := by rw [← Measure.map_map mA mt,same]
    exact (Measure.map_map (mf.comp mo) mb).symm.trans
      ((congrArg (Measure.map (F ∘ out)) (e.trans w.symm)).trans
        (Measure.map_map (mf.comp mo) (mA.comp mt)))
  have mi : Measurable (fun w => wideAt s k x (out (A w))) := (wideAtMeas _ _ _).comp (mo.comp mA)
  have mj : Measurable (fun w => wideAt s k x (D w)) := (wideAtMeas _ _ _).comp md
  have iq := (integrable_map_measure mi.aestronglyMeasurable mt.aemeasurable).mp
    (by rw [same]; exact i)
  have j := retainOrder mA md out mo le (md.comp mt) mb joint
  have ht := ae_of_ae_map mt.aemeasurable (same.symm ▸ le :
    ∀ᵐ w ∂Q.map T, (D w : Measure ℝ) ≤ out (A w))
  obtain ⟨ic,b⟩ := sharedMeanPrice ma mb' md' eq iq
    (ht.and j |>.mono fun z hz => ⟨zoomMono hz.1 _ _ _,zoomMono hz.2 _ _ _⟩)
  refine ⟨ic,b.trans_eq ?_⟩
  erw [← integral_map mt.aemeasurable mi.aestronglyMeasurable,
    ← integral_map mt.aemeasurable mj.aestronglyMeasurable,same]

theorem priceMap {U V : Y → FiniteMeasure ℝ} {d : ℝ}
    (mu : Measurable U) (mv : Measurable V) (mb : Measurable B)
    (hp : priceAt Q (U ∘ B) (V ∘ B) d) : priceAt (Q.map B) U V d := by
  have m := (spliceMeas mu mv).aestronglyMeasurable (μ:=Q.map B)
  rw [priceAt,integrable_map_measure m mb.aemeasurable,integral_map mb.aemeasurable m]
  exact hp

noncomputable def pairAt (s k x y : ℝ) (ν : FiniteMeasure ℝ) :=
  (focus s k x ν, focus s k y ν)

noncomputable def replacements (μ : Measure (FiniteMeasure ℝ)) (s k x y dl dr : ℝ) : Prop :=
  ∃ Q : Measure ((FiniteMeasure ℝ × FiniteMeasure ℝ) × (FiniteMeasure ℝ × FiniteMeasure ℝ)),
    IsProbabilityMeasure Q ∧ Q.fst = μ.map (pairAt s k x y) ∧
    Q.snd = (μ.map (focus s k x)).prod (μ.map (focus s k y)) ∧
    priceAt Q (fun z => z.1.1) (fun z => z.2.1) dl ∧
    priceAt Q (fun z => z.1.2) (fun z => z.2.2) dr


variable [IsProbabilityMeasure P] [StandardBorelSpace Y] [Nonempty Y]
    {L R : S → FiniteMeasure ℝ}

theorem replacementsOfIndependent (mA : Measurable A) (mo : Measurable out)
    (mL : Measurable L) (mR : Measurable R)
    (ind : P.map (fun w => (L w,R w)) = (P.map L).prod (P.map R))
    (lo : ∀ᵐ w ∂P, (L w : Measure ℝ) ≤ out (A w))
    (ro : ∀ᵐ w ∂P, (R w : Measure ℝ) ≤ out (A w))
    (ix : Integrable (fun w => wideAt s k x (out (A w))) P)
    (iy : Integrable (fun w => wideAt s k y (out (A w))) P) :
    replacements (P.map (out ∘ A)) s k x y
      (2*((∫ w, wideAt s k x (out (A w)) ∂P) - ∫ w, wideAt s k x (L w) ∂P))
      (2*((∫ w, wideAt s k y (out (A w)) ∂P) - ∫ w, wideAt s k y (R w) ∂P)) := by
  let Q := resample P A mL mR
  let f := focus s k x ∘ out
  let g := focus s k y ∘ out
  let U := pairAt s k x y ∘ out ∘ A
  let V := Prod.map f g
  have mf : Measurable f := (focusMeas _ _ _).comp mo
  have mg : Measurable g := (focusMeas _ _ _).comp mo
  have mp : Measurable (pairAt s k x y) := (focusMeas _ _ _).prodMk (focusMeas _ _ _)
  have mu : Measurable U := mp.comp (mo.comp mA)
  have mv : Measurable V := mf.prodMap mg
  let W : (S × Y × Y) → _ := fun z => (U z.1,V z.2)
  have mw : Measurable W := (mu.comp measurable_fst).prodMk (mv.comp measurable_snd)
  obtain ⟨pQ,e,a,b,c⟩ := resampleLaw mA mL mR ind
  have same : Q.map Prod.fst = P := e
  have prod : Q.map Prod.snd = (P.map A).prod (P.map A) := a
  have il := retainedPrice mA mL mo lo ix measurable_fst measurable_snd.fst same b
  have ir := retainedPrice mA mR mo ro iy measurable_fst measurable_snd.snd same c
  refine ⟨Q.map W,(Measure.isProbabilityMeasure_map_iff mw.aemeasurable).mpr pQ,?_,?_,
    priceMap measurable_fst.fst measurable_snd.fst mw il,
    priceMap measurable_fst.snd measurable_snd.snd mw ir⟩
  · change (Q.map W).map Prod.fst = _
    rw [Measure.map_map measurable_fst mw,Measure.map_map mp (mo.comp mA)]
    exact (Measure.map_map mu measurable_fst).symm.trans (congrArg (Measure.map U) same)
  · change (Q.map W).map Prod.snd = _
    rw [Measure.map_map measurable_snd mw]
    change Q.map (V ∘ Prod.snd) = _
    rw [← Measure.map_map mv measurable_snd,prod]
    unfold V
    rw [← Measure.map_prod_map _ _ mf mg,Measure.map_map mf mA,Measure.map_map mg mA,
      Measure.map_map (focusMeas _ _ _) (mo.comp mA),Measure.map_map (focusMeas _ _ _) (mo.comp mA)]
    rfl

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem regularReplacements {U : S → FiniteMeasure ℝ} (mU : Measurable U)
    (reg : ∀ᵐ w ∂P, U w ∈ Shift.regularMeasures)
    (mL : Measurable L) (mR : Measurable R)
    (ind : P.map (fun w => (L w,R w)) = (P.map L).prod (P.map R))
    (lo : ∀ᵐ w ∂P, (L w : Measure ℝ) ≤ U w)
    (ro : ∀ᵐ w ∂P, (R w : Measure ℝ) ≤ U w)
    (ix : Integrable (fun w => wideAt s k x (U w)) P)
    (iy : Integrable (fun w => wideAt s k y (U w)) P) :
    replacements (P.map U) s k x y
      (2*((∫ w, wideAt s k x (U w) ∂P) - ∫ w, wideAt s k x (L w) ∂P))
      (2*((∫ w, wideAt s k y (U w) ∂P) - ∫ w, wideAt s k y (R w) ∂P)) := by
  let A := Shift.recoveredProfile ∘ U
  have ma : Measurable A := Shift.measurable_recover.comp mU
  have e : Shift.assemble ∘ A =ᵐ[P] U := reg.mono fun _ h => Shift.assemble_recover h
  have ex := e.fun_comp (wideAt s k x)
  have ey := e.fun_comp (wideAt s k y)
  have z := replacementsOfIndependent ma Shift.measurable_assemble mL mR ind
    (lo.and e |>.mono fun w h => h.1.trans_eq (congrArg (fun ν : FiniteMeasure ℝ => (ν : Measure ℝ)) h.2.symm))
    (ro.and e |>.mono fun w h => h.1.trans_eq (congrArg (fun ν : FiniteMeasure ℝ => (ν : Measure ℝ)) h.2.symm))
    (ix.congr ex.symm) (iy.congr ey.symm)
  rw [Measure.map_congr e] at z
  erw [integral_congr_ae ex,integral_congr_ae ey] at z
  exact z

end CriticalGeometry
