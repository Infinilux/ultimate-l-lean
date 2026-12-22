import UltimateL_WoodinDerivedHCAbsoluteness
import UltimateL_WoodinBoundedHC

/-! # The actual cofinal HC union in Steel's Lemma 6.3

All stages are literal restrictions of one ordinary collapse generic.
Larger-stage inclusions recover the smaller filters and preserve their
ground names. Cofinal capture uses the actual HC-name theorem. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows

universe u uι

private theorem counted_up {D E : Structure.{u}} (ZD : D.Models ZF) (ZE : E.Models ZF)
    (f : FullMap D E) {w x : D.Domain} (hc : Kh_counted_d w x) :
    Kh_counted_d (f.map w) (f.map x) := by
  obtain ⟨T,h,c⟩ := hc
  let ρ : Env D 4 := ⟨fun k => [w,T,h,x].get k,fun _ => T⟩
  have moved : Kc_cover_d (f.map w) (f.map T) (f.map h) (f.map x) :=
    (kc_cover_sat_l ZE.1 (image_env_l f.map ρ) (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l f.map f.inj f.full (kc_cover_delta_l ..) ρ).mp
        ((kc_cover_sat_l ZD.1 ρ (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)).mpr c))
  exact ⟨f.map T,f.map h,moved⟩

section
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ P R : M.Domain} {G : M.Domain → Prop}
local_alias "E" => extension_l M Z P R P G
variable (e : FullMap M E)

/-- A bounded stage carries its literal quotient and a checked map into
the endpoint of the same actual ordinary collapse. -/
structure OrdinaryHCStage where
  α : M.Domain
  lt : M.mem α δ
  K₀ : M.Domain
  P₀ : M.Domain
  R₀ : M.Domain
  low : Levy Z w α K₀ P₀ R₀
  gen : Generic_d M P₀ R₀ P₀ (fun p => M.mem p P₀ ∧ G p)
  j : FullMap M (extension_l M Z P₀ R₀ P₀ (fun p => M.mem p P₀ ∧ G p))
  i : FullMap (extension_l M Z P₀ R₀ P₀ (fun p => M.mem p P₀ ∧ G p)) E
  ground : ∀ a, Gval_d M P₀ R₀ P₀ (fun p => M.mem p P₀ ∧ G p) a (j.map a)
  square : ∀ a, i.map (j.map a) = e.map a

namespace OrdinaryHCStage
variable {C e}

noncomputable abbrev model (s : OrdinaryHCStage (w:=w) (δ:=δ) C e) : Structure.{u} :=
  extension_l M Z s.P₀ s.R₀ s.P₀ (fun p => M.mem p s.P₀ ∧ G p)

theorem zfc (s : OrdinaryHCStage (w:=w) (δ:=δ) C e) : s.model.Models ZFC :=
  preserves_zfc_l (Levy.poset Z s.low) C s.gen

def hc (s : OrdinaryHCStage (w:=w) (δ:=δ) C e) (x : E.Domain) : Prop :=
  ∃ y, Kh_counted_d (s.j.map w) y ∧ s.i.map y = x

private theorem literal_between {α β K L P₁ R₁ P₂ R₂ : M.Domain}
    (low : Levy Z w α K P₁ R₁) (high : Levy Z w β L P₂ R₂)
    (oα : M.IsOrdinal α) (incl : M.MemberSubset α β) (hw : M.IsOmega w)
    {F : M.Domain → Prop} (g : Generic_d M P₂ R₂ P₂ F) :
    let H := fun q => M.mem q P₁ ∧ F q
    Generic_d M P₁ R₁ P₁ H ∧
    ∃ i : FullMap (extension_l M Z P₁ R₁ P₁ H) (extension_l M Z P₂ R₂ P₂ F),
      ∀ τ x, Qval_d M P₁ R₁ P₁ H τ x → Qval_d M P₂ R₂ P₂ F τ (i.map x) := by
  intro H
  let O₁ := Levy.poset Z low
  let O₂ := Levy.poset Z high
  obtain ⟨J,reg,edge⟩ := initial_embedding C low high oα incl hw
  have same : Pull_generic_d M J F = H := by
    funext p
    apply propext
    exact ⟨fun ⟨q,pq,gq⟩ => let ⟨hp,eq⟩ := (edge p q).mp pq; ⟨hp,eq.symm ▸ gq⟩,
      fun ⟨hp,gp⟩ => ⟨p,(edge p p).mpr ⟨hp,rfl⟩,gp⟩⟩
  have inh := reg.pull_inhabited_l O₁ Z g
  have lowGen := reg_generic_l O₁ O₂ Z reg g inh
  have ex := stage_extension_l O₁ O₂ Z reg g inh
  rw [same] at lowGen ex
  obtain ⟨k,values,full,inj⟩ := ex
  exact ⟨lowGen,⟨⟨k,inj,full⟩,fun τ x tx => values x τ τ tx
    (nmap_identity_l Z (fun p q => (edge p q).trans (and_congr_right fun _ => eq_comm)) (qval_name_l tx))⟩⟩


/-- To compare actual HC values, it is enough that the maps coincide
on checked ground objects. Reals are subsets of the checked ω×ω;
then the two images of a rooted real code give the same HC object. -/
private theorem counted_maps_agree (s : OrdinaryHCStage (w:=w) (δ:=δ) C e)
    (ZE : E.Models ZF) (hw : M.IsOmega w) (f g : FullMap s.model E)
    (checks : ∀ a, f.map (s.j.map a) = g.map (s.j.map a))
    {x : s.model.Domain} (hc : Kh_counted_d (s.j.map w) x) :
    f.map x = g.map x := by
  let ZS := ZFC.models_zf_l s.zfc
  let IS := kp_pair_l (ZF.modelsKP ZS)
  let IE := kp_pair_l (ZF.modelsKP ZE)
  have hwS := image_omega_kp_l s.j.map s.j.inj s.j.full Z (ZF.modelsKP ZS) hw
  have hwE := image_omega_kp_l f.map f.inj f.full ZS (ZF.modelsKP ZE) hwS
  obtain ⟨prod,cart⟩ := ZF.exists_cartesianProduct Z I w w
  have box := image_product_l (hEN:=ZS.1) (hPN:=KP.exists_pair (ZF.modelsKP ZS)) s.j.map s.j.inj s.j.full cart
  have equalOnReals {r : s.model.Domain} (hr : Fn0_d (s.j.map w) (s.j.map w) r) : f.map r = g.map r := by
    have pred x (hx : s.model.mem x r) : f.map x = g.map x := by
      obtain ⟨a,aw,b,bw,pair⟩ := hr.1 x hx
      have hbox := (box x).mpr ⟨a,aw,b,bw,pair⟩
      obtain ⟨o,_,rfl⟩ := (s.j.full prod x).mp hbox
      exact checks o
    apply ZE.1.eq_of_same_members
    intro y
    exact (f.full r y).trans ((exists_congr fun z => and_congr_right fun hz => by rw [pred z hz]).trans (g.full r y).symm)
  obtain ⟨z,empty,zw⟩ := hw.1.1
  let a := s.j.map z
  have aw := s.j.mem.mpr zw
  have ae y : ¬ E.mem y (f.map a) := fun hy => by
    obtain ⟨q,hq,_⟩ := (f.full a y).mp hy
    obtain ⟨u,hu,_⟩ := (s.j.full z q).mp hq
    exact empty u hu
  obtain ⟨p,q,idx⟩ := kc_index_exists_l ZS hwS
  obtain ⟨T,h,cover⟩ := hc
  obtain ⟨b,D,F,real,iso⟩ := kc_object_encode_l ZS hwS aw idx cover
  have idxE := idx.image_l ZS ZE f.map f.inj f.full hwS
  have left := iso.image_l ZS ZE f.map f.inj f.full
  have right := iso.image_l ZS ZE g.map g.inj g.full
  have wz : f.map a = g.map a := checks z
  have wp : f.map p = g.map p := equalOnReals idx.fst
  have wq : f.map q = g.map q := equalOnReals idx.snd
  have wb : f.map b = g.map b := equalOnReals real.1
  rw [← checks w,← wz,← wp,← wq,← wb] at right
  obtain ⟨Baire,br⟩ := baire_exists_l IE ZE hwE
  have all r (hr : Fn0_d (f.map (s.j.map w)) (f.map (s.j.map w)) r) : E.mem r Baire :=
    (br.2 r).mpr (fn0_function_l (ZF.modelsKP ZE) hr)
  have yes := (kc_eq_truth_l ZE hwE idxE ae (f.mem.mpr aw) (A:=Baire) all left left).mpr rfl
  exact (kc_eq_truth_l ZE hwE idxE ae (f.mem.mpr aw) (A:=Baire) all left right).mp yes

/-- The actual choice of a checked inclusion into the whole quotient
does not affect the HC stage order. Commutativity on counted values
follows from coherence on checked parameters and rooted real codes. -/
theorem bridge (s t : OrdinaryHCStage (w:=w) (δ:=δ) C e)
    (ZE : E.Models ZF)
    (oδ : M.IsOrdinal δ) (incl : M.MemberSubset s.α t.α) (hw : M.IsOmega w) :
    ∃ f : FullMap s.model t.model,
      (∀ a, f.map (s.j.map a) = t.j.map a) ∧
      ∀ x, Kh_counted_d (s.j.map w) x → t.i.map (f.map x) = s.i.map x := by
  have subCarrier x (hx : M.mem x s.P₀) : M.mem x t.P₀ := by
    obtain ⟨J,reg,edge⟩ := initial_embedding C s.low t.low (oδ.mem s.lt) incl hw
    exact (reg.domain _ _ ((edge x x).mpr ⟨hx,rfl⟩)).2.2.1
  have filters : (fun q => M.mem q s.P₀ ∧ (M.mem q t.P₀ ∧ G q)) = (fun q => M.mem q s.P₀ ∧ G q) := by
    funext q
    exact propext ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,subCarrier q h.1,h.2⟩⟩
  have bridge := literal_between (C := C) s.low t.low (oδ.mem s.lt) incl hw t.gen
  dsimp only at bridge
  rw (config := { transparency := .all }) [filters] at bridge
  obtain ⟨_,f,keep⟩ := bridge
  have chk a : f.map (s.j.map a) = t.j.map a := by
    obtain ⟨p,τ,hp,ck,tx⟩ := s.ground a
    have val : Gval_d M t.P₀ t.R₀ t.P₀ (fun q => M.mem q t.P₀ ∧ G q) a (f.map (s.j.map a)) :=
      ⟨p,τ,⟨subCarrier p hp.1,hp.2⟩,ck,keep _ _ tx⟩
    exact val.unique_l (Levy.poset Z t.low) Z t.gen (t.ground a)
  refine ⟨f,chk,fun x hx => ?_⟩
  exact counted_maps_agree s ZE hw (f.composed t.i) s.i
    (fun a => (congrArg t.i.map (chk a)).trans ((t.square a).trans (s.square a).symm)) hx

theorem hc_mono (s t : OrdinaryHCStage (w:=w) (δ:=δ) C e)
    (ZE : E.Models ZF) (oδ : M.IsOrdinal δ) (incl : M.MemberSubset s.α t.α)
    (hw : M.IsOmega w) : ∀ x, s.hc x → t.hc x := by
  obtain ⟨f,chk,comm⟩ := s.bridge t ZE oδ incl hw
  rintro x ⟨y,hy,eq⟩
  exact ⟨f.map y,chk w ▸ counted_up (ZFC.models_zf_l s.zfc) (ZFC.models_zf_l t.zfc) f hy,(comm y hy).trans eq⟩

end OrdinaryHCStage

variable {k : M.Domain} (high : Levy Z w δ k P R)
variable (gen : Generic_d M P R P G)
variable (ground : ∀ a, Gval_d M P R P G a (e.map a))

include high gen ground in
/-- Every height has its actual ordinary HC stage in the common
quotient. Neither an elementary map nor a separate generic is chosen. -/
theorem ordinary_hc_stage_exists_at (hw : M.IsOmega w) (oδ : M.IsOrdinal δ)
    {α : M.Domain} (aδ : M.mem α δ) :
    ∃ s : OrdinaryHCStage (w:=w) (δ:=δ) C e, s.α = α := by
  obtain ⟨K₀,P₀,R₀,low⟩ := levy_exists Z w α
  obtain ⟨g,i,keep⟩ := OrdinaryHCStage.literal_between (C:=C) low high
    (oδ.mem aδ) (oδ.transitive.memberSubset aδ) hw gen
  let O := Levy.poset Z low
  obtain ⟨q,hq⟩ := g.inhabited
  obtain ⟨j,ck,jf,ji⟩ := check_map_l O Z g hq
  have jg x := (gval_check_map_l O Z g hq j ck x (j x)).mpr rfl
  have comm x : i.map (j x) = e.map x := by
    obtain ⟨p,τ,hp,ct,tx⟩ := jg x
    have lifted : Gval_d M P R P G x (i.map (j x)) := ⟨p,τ,hp.2,ct,keep _ _ tx⟩
    exact lifted.unique_l (Levy.poset Z high) Z gen (ground x)
  exact ⟨⟨α,aδ,K₀,P₀,R₀,low,g,⟨j,ji,jf⟩,i,jg,comm⟩,rfl⟩

#print axioms ordinary_hc_stage_exists_at

include high gen ground in
/-- Every actual HC element is already in a bounded stage of any chosen
cofinal family of literal stages, not merely in some bounded stage. -/
theorem hc_union_cofinally (hw : M.IsOmega w) (wδ : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    {ι : Type uι} (stage : ι → OrdinaryHCStage (w:=w) (δ:=δ) C e)
    (cofinal : ∀ α, M.mem α δ → ∃ a, M.MemberSubset α (stage a).α)
    (x : E.Domain) : Kh_counted_d (e.map w) x ↔ ∃ a, (stage a).hc x := by
  let ZE := preserves_zf_l (Levy.poset Z high) Z gen
  constructor
  · intro hx
    obtain ⟨α,aδ,K,P₀,R₀,low,g,j,i,jg,sq,y,hy,eq⟩ :=
      (hc_union_at_inaccessible C high gen e ground hw wδ reg sl x).mp hx
    let s : OrdinaryHCStage (w:=w) (δ:=δ) C e := ⟨α,aδ,K,P₀,R₀,low,g,j,i,jg,sq⟩
    obtain ⟨a,ha⟩ := cofinal α aδ
    exact ⟨a,s.hc_mono (stage a) ZE reg.isCardinal.1 ha hw x ⟨y,hy,eq⟩⟩
  · rintro ⟨a,y,hy,rfl⟩
    let s := stage a
    exact (s.square w) ▸ counted_up (ZFC.models_zf_l s.zfc) ZE s.i hy

#print axioms hc_union_cofinally

section ActualPredicate
variable {C e}

private theorem mapped_hc_truth (s : OrdinaryHCStage (w:=w) (δ:=δ) C e)
    {Astar : E.Domain} {A : s.model.Domain}
    (trace : ∀ y, Kh_counted_d (s.j.map w) y → (s.model.mem y A ↔ E.mem (s.i.map y) Astar))
    {n} (φ : Kh_form_m n) (v : Fin n → s.model.Domain) (hv : ∀ i, Kh_counted_d (s.j.map w) (v i)) :
    Kh_truth_d A (Kh_counted_d (s.j.map w)) φ v ↔ Kh_truth_d Astar s.hc φ (s.i.map ∘ v) := by
  induction φ with
  | falsum => rfl
  | equal i j => exact s.i.inj.eq_iff.symm
  | member i j => exact s.i.mem.symm
  | holds i => exact trace _ (hv i)
  | neg φ ih => exact not_congr (ih v hv)
  | conj φ ψ ih jh => exact and_congr (ih v hv) (jh v hv)
  | existsE φ ih =>
    change (∃ y, Kh_counted_d (s.j.map w) y ∧ Kh_truth_d A (Kh_counted_d (s.j.map w)) φ (Fin.cases y v)) ↔
      ∃ y, s.hc y ∧ Kh_truth_d Astar s.hc φ (Fin.cases y (s.i.map ∘ v))
    have shape (y : s.model.Domain) :
        s.i.map ∘ Fin.cases y v = Fin.cases (s.i.map y) (s.i.map ∘ v) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    constructor
    · rintro ⟨y,hy,good⟩
      exact ⟨s.i.map y,⟨y,hy,rfl⟩,shape y ▸ (ih _ (Fin.cases hy hv)).mp good⟩
    · rintro ⟨y,⟨z,hz,rfl⟩,good⟩
      exact ⟨z,hz,(ih _ (Fin.cases hz hv)).mpr ((shape z).symm ▸ good)⟩

private theorem directed_kh_truth {N : Structure.{u}} {ι : Type uι}
    {A : N.Domain} {P : N.Domain → Prop} (part : ι → N.Domain → Prop)
    (sub : ∀ a x, part a x → P x) (covers : ∀ x, P x → ∃ a, part a x)
    (join : ∀ a b, ∃ c, (∀ x, part a x → part c x) ∧ (∀ x, part b x → part c x))
    (pairElem : ∀ a b, (∀ x, part a x → part b x) →
      ∀ {n} (φ : Kh_form_m n) (v : Fin n → N.Domain), (∀ i, part a (v i)) →
        (Kh_truth_d A (part a) φ v ↔ Kh_truth_d A (part b) φ v))
    {n} (φ : Kh_form_m n) (a : ι) (v : Fin n → N.Domain) (hv : ∀ i, part a (v i)) :
    Kh_truth_d A (part a) φ v ↔ Kh_truth_d A P φ v := by
  induction φ generalizing a with
  | falsum => rfl
  | equal _ _ => rfl
  | member _ _ => rfl
  | holds _ => rfl
  | neg φ ih => exact not_congr (ih a v hv)
  | conj φ ψ ih jh => exact and_congr (ih a v hv) (jh a v hv)
  | existsE φ ih =>
    constructor
    · rintro ⟨x,hx,yes⟩
      exact ⟨x,sub a x hx,(ih _ _ (Fin.cases hx hv)).mp yes⟩
    · rintro ⟨x,hx,yes⟩
      obtain ⟨b,hb⟩ := covers x hx
      obtain ⟨c,ac,bc⟩ := join a b
      have cv i := ac _ (hv i)
      have cx := bc x hb
      exact (pairElem a c ac (.existsE φ) v hv).mpr ⟨x,cx,(ih _ _ (Fin.cases cx cv)).mpr yes⟩

include high gen ground in
/-- The HC comparison in Steel 6.3 for a cofinal family of actual
bounded collapse stages. The union coverage, coherent stage maps,
finite codes, and all HC elementary comparisons are derived, not
assumed. The remaining tree input is Steel's shared representation for
the real formulas, now only on bounded comparisons. -/
theorem hc_truth_of_cofinal_collapse_catalogs (hw : M.IsOmega w) (wδ : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    {ι : Type uι} (stage : ι → OrdinaryHCStage (w:=w) (δ:=δ) C e)
    (cofinal : ∀ α, M.mem α δ → ∃ a, M.MemberSubset α (stage a).α)
    (Astar : E.Domain) (A Rr : ∀ a, (stage a).model.Domain)
    (baire : ∀ a, Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (stage a).zfc)))
      ((stage a).j.map w) (Rr a))
    (asub : ∀ a, (stage a).model.MemberSubset (A a) (Rr a))
    (trace : ∀ a y, Kh_counted_d ((stage a).j.map w) y →
      ((stage a).model.mem y (A a) ↔ E.mem ((stage a).i.map y) Astar))
    (catalog : ∀ a b, M.MemberSubset (stage a).α (stage b).α →
      ∀ (f : FullMap (stage a).model (stage b).model),
      (∀ x, f.map ((stage a).j.map x) = (stage b).j.map x) →
      (∀ x, Kh_counted_d ((stage a).j.map w) x → (stage b).i.map (f.map x) = (stage a).i.map x) →
      HcSharedFormulaTrees (ZFC.models_zf_l (stage a).zfc) (ZFC.models_zf_l (stage b).zfc)
        f ((stage a).j.map w) (A a) (Rr a) (A b) (Rr b))
    {n} (a : ι) (φ : Kh_form_m n) (v : Fin n → (stage a).model.Domain)
    (hv : ∀ i, Kh_counted_d ((stage a).j.map w) (v i)) :
    Kh_truth_d (A a) (Kh_counted_d ((stage a).j.map w)) φ v ↔
      Kh_truth_d Astar (Kh_counted_d (e.map w)) φ ((stage a).i.map ∘ v) := by
  let ZE := preserves_zf_l (Levy.poset Z high) Z gen
  let part := fun a => (stage a).hc
  have covers x := hc_union_cofinally C e high gen ground hw wδ reg sl stage cofinal x
  have joined a b : ∃ c, (∀ x, part a x → part c x) ∧ (∀ x, part b x → part c x) := by
    have ord := reg.isCardinal.1
    rcases ord.compare_eq_l Z.1 (stage a).lt (stage b).lt with eq | lt | gt
    · exact ⟨b,(stage a).hc_mono (stage b) ZE ord (fun _ h => eq ▸ h) hw,fun _ h => h⟩
    · exact ⟨b,(stage a).hc_mono (stage b) ZE ord ((ord.mem (stage b).lt).transitive.memberSubset lt) hw,fun _ h => h⟩
    · exact ⟨a,fun _ h => h,(stage b).hc_mono (stage a) ZE ord ((ord.mem (stage a).lt).transitive.memberSubset gt) hw⟩
  have atOrdered (a b : ι) (inc : M.MemberSubset (stage a).α (stage b).α)
      {m} (ψ : Kh_form_m m) (u : Fin m → E.Domain) (hu : ∀ i, part a (u i)) :
      Kh_truth_d Astar (part a) ψ u ↔ Kh_truth_d Astar (part b) ψ u := by
    classical
    let d (i : Fin m) := Classical.choose (hu i)
    have ds i := Classical.choose_spec (hu i)
    obtain ⟨f,chk,comm⟩ := (stage a).bridge (stage b) ZE reg.isCardinal.1 inc hw
    let Z₁ := ZFC.models_zf_l (stage a).zfc
    let Z₂ := ZFC.models_zf_l (stage b).zfc
    let I₁ := kp_pair_l (ZF.modelsKP Z₁)
    let I₂ := kp_pair_l (ZF.modelsKP Z₂)
    have βb : Baire_d I₂ (f.map ((stage a).j.map w)) (Rr b) := (chk w).symm ▸ baire b
    have dc₁ := ZFC.dc_l I₁ (stage a).zfc (baire a).1
    have dc₂ := ZFC.dc_l I₂ (stage b).zfc βb.1
    have step := hc_truth_of_shared_formula_trees Z₁ Z₂ f (baire a).1 dc₁ dc₂
      (baire a) βb (asub a) (asub b) (catalog a b inc f chk comm) ψ d (fun i => (ds i).1)
    rw [chk w] at step
    have db i : Kh_counted_d ((stage b).j.map w) ((f.map ∘ d) i) :=
      (chk w) ▸ counted_up Z₁ Z₂ f (ds i).1
    have u₁ : (stage a).i.map ∘ d = u := funext fun i => (ds i).2
    have u₂ : (stage b).i.map ∘ (f.map ∘ d) = u := funext fun i => (comm _ (ds i).1).trans (ds i).2
    have lo := mapped_hc_truth (stage a) (trace a) ψ d (fun i => (ds i).1)
    have hi := mapped_hc_truth (stage b) (trace b) ψ (f.map ∘ d) db
    rw [u₁] at lo
    rw [u₂] at hi
    exact lo.symm.trans (step.trans hi)
  have allPairs a b (ab : ∀ z, part a z → part b z)
      {m} (ψ : Kh_form_m m) (u : Fin m → E.Domain) (hu : ∀ i, part a (u i)) :
      Kh_truth_d Astar (part a) ψ u ↔ Kh_truth_d Astar (part b) ψ u := by
    have ord := reg.isCardinal.1
    rcases ord.compare_eq_l Z.1 (stage a).lt (stage b).lt with eq | lt | gt
    · exact atOrdered a b (fun _ h => eq ▸ h) ψ u hu
    · exact atOrdered a b ((ord.mem (stage b).lt).transitive.memberSubset lt) ψ u hu
    · exact (atOrdered b a ((ord.mem (stage a).lt).transitive.memberSubset gt) ψ u (fun i => ab _ (hu i))).symm
  exact (mapped_hc_truth (stage a) (trace a) φ v hv).trans
    (directed_kh_truth part (fun a z hz => (covers z).mpr ⟨a,hz⟩) (fun x => (covers x).mp)
      joined allPairs φ a ((stage a).i.map ∘ v) (fun i => ⟨v i,hv i,rfl⟩))

#print axioms hc_truth_of_cofinal_collapse_catalogs
end ActualPredicate

end
end UltimateL.Intro.WeakCollapse
