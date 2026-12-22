import UltimateL_WoodinRemark44
import YesMetaZFC.SetTheory.InnerModel.HOD.Presentation
import UltimateL_Intro_GameClosed

namespace UltimateL.Intro.Remark44
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing Wadge WeakCollapse
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {w R T E V κ i j F L H J σ τ r r' : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate MapsOnto / mapsOnto_m (R κ) in M :=
  ⟪∃ F, (∀ i ∈ κ, ∀ x ∈ R, ∀ y ∈ R, rd_entry0_sat_l(i,x,F) → rd_entry0_sat_l(i,y,F) → x = y) ∧
    ∀ x ∈ R, ∃ i ∈ κ, rd_entry0_sat_l(i,x,F)⟫

variable (b : Bool) in
set_predicate Fits / fits_m (w R T E V F i r) in M :=
  ⟪∃ c ∈ R, rd_entry0_sat_l(i,c,F) ∧ Gs_follows_d[b] (w,T,E,V,c,r)⟫

theorem shortest {p : M.Domain} (real : Baire_d I w R)
    (all : ∀ x, M.mem x R → Ob_d (M := M) p x) :
    ∃ κ, M.IsOrdinal κ ∧ MapsOnto (M := M) R κ ∧
      ∀ i, M.mem i κ → ¬MapsOnto (M := M) R i := by
  obtain ⟨a,C,f,oa,sub,_,_,ev,onto⟩ := ob_code_graph_l Z (baire_ob Z real p) all
  have ha : MapsOnto (M := M) R a := by
    refine ⟨f,?_,?_⟩
    · intro i _ x _ y _ ex ey
      rw [ob_eval_unique_l I Z ((ev i x).mp ex).2 ((ev i y).mp ey).2]
      exact fun _ => Iff.rfl
    intro x hx
    obtain ⟨i,e⟩ := onto x hx
    exact ⟨i,sub i ((ev i x).mp e).1,e⟩
  let φ : UnarySchema 1 := ⟨closedₛ[mapsOnto_m_freeClosed _ _ rfl rfl] mapsOnto_m (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => R,fun _ => R⟩
  have sat o : φ.denote ρ o ↔ MapsOnto (M := M) R o := by
    simp only [schema_eval,φ,mapsOnto_sat_l Z.1]
    rfl
  obtain ⟨κ,ord,h,least⟩ := ZF.ordinal_min_l Z φ ρ oa ((sat a).mpr ha)
  exact ⟨κ,ord,(sat κ).mp h,fun i hi bad => least i hi ((sat i).mpr bad)⟩

/-- Two internal strategies fix at most one play, even if the external
natural numbers are a proper initial segment of the internal ones. -/
theorem one_play (hw : M.IsOmega w) (finite : Fseq_space_d I w w T)
    (num : M.IsSetFunctionFromTo I E T w)
    (fs : M.IsSetFunctionFromTo I σ w w) (ft : M.IsSetFunctionFromTo I τ w w)
    (fr : M.IsSetFunctionFromTo I r w w) (fr' : M.IsSetFunctionFromTo I r' w w)
    (a : Gs_follows_d (M := M) true w T E V σ r)
    (b : Gs_follows_d (M := M) false w T E V τ r)
    (a' : Gs_follows_d (M := M) true w T E V σ r')
    (b' : Gs_follows_d (M := M) false w T E V τ r') : r = r' := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  obtainₛ D,hD := ⟪n ∈ w | ∃ d, rd_entry0_sat_l(n,d,r) ∧ ¬rd_entry0_sat_l(n,d,r')⟫
  have agree (i) (hi : M.mem i w) : MatchAt (M := M) i r r' := by
    intro d e
    apply Classical.byContradiction
    intro bad
    obtain ⟨n,hn,least⟩ := ow.wellOrder.least D (fun k hk => ((hD k).mp hk).1)
      ⟨i,(hD i).mpr ⟨hi,d,e,bad⟩⟩
    obtain ⟨nw,x,ex,miss⟩ := (hD n).mp hn
    obtain ⟨s,fsn,cut,_⟩ := ds_prefix_l I Z hw fr nw
    have cut' := transfer_cut Z hw nw fr fr' cut (by
      intro k kn v ev
      apply Classical.byContradiction
      intro no
      have kw := ow.transitive n nw k kn
      rcases least k ((hD k).mpr ⟨kw,v,ev,no⟩) with eq | lt
      · exact ow.wellOrder.linear.irrefl k kw ((eq k).mp kn)
      · exact ow.wellOrder.linear.irrefl n nw (ow.wellOrder.linear.trans n nw k kw n nw lt kn))
    obtain ⟨y,yw,ey⟩ := fr'.2.2 n nw
    have same {p : Bool} {c} (fc : M.IsSetFunctionFromTo I c w w)
        (u : Gs_follows_d (M := M) p w T E V c r)
        (v : Gs_follows_d (M := M) p w T E V c r')
        (turn : Gs_turn_d (M := M) p V n) : x = y := by
      have hs := (finite s).mpr ⟨n,nw,fsn⟩
      have f := fn0_of_function_l (ZF.modelsKP Z) fsn
      obtain ⟨j,_,ej,ux⟩ := u n nw turn s hs f ((ds_restrict_iff_l I fsn fr.1).mp cut)
        x (fr.output_mem_of_pairMember ex) ex
      obtain ⟨k,_,ek,vy⟩ := v n nw turn s hs f ((ds_restrict_iff_l I fsn fr'.1).mp cut') y yw ey
      obtain rfl := num.1.2 s j k ej ek
      exact fc.1.2 j x y ux vy
    have xy : x = y := (Classical.em (M.mem n V)).elim (same fs a a') (same ft b b')
    exact miss (xy.symm ▸ ey)
  apply fr.1.1.eq_of_pairMember_iff Z.1 fr'.1.1
  intro n x
  refine ⟨fun e => agree n (fr.input_mem_of_pairMember e) x e,?_⟩
  intro e
  have hn := fr'.input_mem_of_pairMember e
  obtain ⟨y,_,ey⟩ := fr.2.2 n hn
  exact (fr'.1.2 n y x (agree n hn y ey) e) ▸ ey

def Indexed (M : Structure) (κ R F : M.Domain) : Prop :=
  ∀ i, M.mem i κ → ∀ x, M.mem x R → ∀ y, M.mem y R →
    Rd_entry_d (M := M) i x F → Rd_entry_d (M := M) i y F → x = y

theorem clash_unique (real : Baire_d I w R) (finite : Fseq_space_d I w w T)
    (num : M.IsSetFunctionFromTo I E T w) (idx : Indexed M κ R F)
    (hi : M.mem i κ) (hj : M.mem j κ) (hr : M.mem r R) (hr' : M.mem r' R)
    (a : Fits (M := M) true w R T E V F i r) (b : Fits (M := M) false w R T E V F j r)
    (a' : Fits (M := M) true w R T E V F i r') (b' : Fits (M := M) false w R T E V F j r') :
    r = r' := by
  obtain ⟨s,hs,es,u⟩ := a
  obtain ⟨t,ht,et,v⟩ := b
  obtain ⟨s',hs',es',u'⟩ := a'
  obtain ⟨t',ht',et',v'⟩ := b'
  obtain rfl := idx i hi s hs s' hs' es es'
  obtain rfl := idx j hj t ht t' ht' et et'
  exact one_play Z real.1 finite num ((real.2 s).mp hs) ((real.2 t).mp ht)
    ((real.2 r).mp hr) ((real.2 r').mp hr') u v u' v'

include Z in
theorem graph_onto {P Q : M.Domain} (rel : M.Domain → M.Domain → Prop)
    (prod : ∀ p, M.mem p P ↔ ∃ j, M.mem j i ∧ ∃ x, M.mem x R ∧ KPair_d M p j x)
    (graph : ∀ p, M.mem p Q ↔ M.mem p P ∧ ∃ j, M.mem j i ∧ ∃ x, M.mem x R ∧
      KPair_d M p j x ∧ rel j x)
    (uniq : ∀ j, M.mem j i → ∀ x, M.mem x R → ∀ y, M.mem y R → rel j x → rel j y → x = y)
    (onto : ∀ x, M.mem x R → ∃ j, M.mem j i ∧ rel j x) : MapsOnto (M := M) R i := by
  have read j x (h : Rd_entry_d (M := M) j x Q) : rel j x := by
    obtain ⟨p,hp,hq⟩ := h
    obtain ⟨_,k,_,y,_,eq,h⟩ := (graph p).mp hq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp eq
    exact h
  refine ⟨Q,?_,?_⟩
  · intro j hj x hx y hy a b
    rw [uniq j hj x hx y hy (read j x a) (read j y b)]
    exact fun _ => Iff.rfl
  intro x hx
  obtain ⟨j,hj,h⟩ := onto x hx
  obtain ⟨p,hp⟩ := I.total j x
  exact ⟨j,hj,p,hp,(graph p).mpr ⟨(prod p).mpr ⟨j,hj,x,hx,hp⟩,j,hj,x,hx,hp,h⟩⟩

theorem distinct (real : Baire_d I w R) : ∃ x, M.mem x R ∧ ∃ y, M.mem y R ∧ x ≠ y := by
  obtain ⟨d,_,hd⟩ := real.1.1.1
  obtain ⟨e,succ,he⟩ := real.1.1.2 d hd
  obtain ⟨x,fx,ex⟩ := ZF.exists_constantFunction Z I (source := w) hd
  obtain ⟨y,fy,ey⟩ := ZF.exists_constantFunction Z I (source := w) he
  refine ⟨x,(real.2 x).mpr fx,y,(real.2 y).mpr fy,?_⟩
  rintro rfl
  have eq := ((ey d d).mp ((ex d d).mpr ⟨hd,rfl⟩)).2
  exact KP.mem_irrefl_d (ZF.modelsKP Z) e (eq ▸ succ.predecessor_mem)

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate FirstReply / firstReply_m (w R T E V F L H J i j y) in M using I :=
  ⟪∃ x ∈ R, ∃ z ∈ R, ∃ r ∈ R, Play(L,H,J,R,r,x,y,z) ∧
    Fits[true] (w,R,T,E,V,F,i,r) ∧ Fits[false] (w,R,T,E,V,F,j,r)⟫

set_predicate SecondReply / secondReply_m (w R T E V F L H J i j x) in M using I :=
  ⟪∃ y ∈ R, ∃ z ∈ R, ∃ r ∈ R, Play(L,H,J,R,r,x,y,z) ∧
    Fits[true] (w,R,T,E,V,F,j,r) ∧ Fits[false] (w,R,T,E,V,F,i,r)⟫
end

set_option maxHeartbeats 1600000 in
/-- AD precludes even a partial enumeration of the reals by ordinals.
On a play, the side whose earliest compatible strategy has priority loses.
Ties are resolved against II. -/
theorem no_shortest (real : Baire_d I w R) (ad : AD_d I)
    (ord : M.IsOrdinal κ) (onto : MapsOnto (M := M) R κ)
    (least : ∀ i, M.mem i κ → ¬MapsOnto (M := M) R i) : False := by
  obtain ⟨F,uniq,cover⟩ := onto
  have idx : Indexed M κ R F := fun i hi x hx y hy ex ey =>
    Z.1.eq_of_same_members x y (uniq i hi x hx y hy ex ey)
  obtain ⟨T,finite⟩ := ZF.fseq_space_exists_l I Z real.1 w
  obtain ⟨E,V,num,_,parity⟩ := gs_setup_l I Z real.1 finite
  obtain ⟨L,H,turns⟩ := turns_exist Z real.1
  obtain ⟨J,pair⟩ := npair_exists_l I Z real.1
  have g : Game Z w R T L H J := ⟨real,finite,turns,pair⟩
  obtainₛ P,pay := ⟪r ∈ R | ∃ i ∈ κ, Fits[false] (w,R,T,E,V,F,i,r) ∧
    ∀ j ∈ i, ¬Fits[true] (w,R,T,E,V,F,j,r)⟫
  have det := (ad_iff_l I Z.1 real finite).mp ad P (fun r hr => ((pay r).mp hr).1)
  rcases (gs_det_iff_l Z real finite num.function parity).mp det with ⟨c,hc,win⟩ | ⟨c,hc,win⟩
  · obtain ⟨i,hi,ei⟩ := cover c hc
    obtain ⟨σ,dec⟩ := gs_decode_l I Z num.function.1 ((real.2 c).mp hc)
    obtainₛ U,hu := ⟪i × R⟫ using I
    obtainₛ Q,hq := ⟪p ∈ U | ∃ j ∈ i, ∃ y ∈ R, kpair0_sat_l(p,j,y) ∧
      FirstReply(w,R,T,E,V,F,L,H,J,i,j,y)⟫ using I
    apply least i hi
    refine graph_onto Z (FirstReply Z w R T E V F L H J i) hu hq ?_ ?_
    · rintro j hj y hy y' hy' ⟨_,_,z,hz,r,hr,p,a,b⟩ ⟨_,_,z',hz',r',hr',p',a',b'⟩
      obtain rfl := clash_unique Z real finite num.function.1 idx hi (ord.transitive i hi j hj)
        hr hr' a b a' b'
      exact (g.unique hy hz hy' hz' p p').2.1
    intro y hy
    apply Classical.byContradiction
    intro no
    have tied z (hz : M.mem z R) :
        ∃ x r, M.mem r R ∧ Play I L H J R r x y z ∧
          Fits (M := M) true w R T E V F i r ∧ Fits (M := M) false w R T E V F i r := by
      obtain ⟨x,hx,r,hr,p,u⟩ := g.first dec.1 hy hz
      have f := (gs_follows_iff_l (ZF.modelsKP Z) true real.1 finite num.function.1
        parity dec ((real.2 r).mp hr)).mpr u
      have a : Fits (M := M) true w R T E V F i r := ⟨c,hc,ei,f⟩
      obtain ⟨_,j,hj,b,early⟩ := (pay r).mp (win r hr f)
      rcases ord.wellOrder.linear.compare i hi j hj with eq | lt | gt
      · obtain rfl := Z.1.eq_of_same_members i j eq
        exact ⟨x,r,hr,p,a,b⟩
      · exact (early i lt a).elim
      · exact (no ⟨j,gt,x,hx,z,hz,r,hr,p,a,b⟩).elim
    obtain ⟨z,hz,z',hz',ne⟩ := distinct Z real
    obtain ⟨_,r,hr,p,a,b⟩ := tied z hz
    obtain ⟨_,r',hr',p',a',b'⟩ := tied z' hz'
    obtain rfl := clash_unique Z real finite num.function.1 idx hi hi hr hr' a b a' b'
    exact ne (g.unique hy hz hy hz' p p').2.2
  · obtain ⟨i,hi,ei⟩ := cover c hc
    obtain ⟨σ,dec⟩ := gs_decode_l I Z num.function.1 ((real.2 c).mp hc)
    obtainₛ U,hu := ⟪i × R⟫ using I
    obtainₛ Q,hq := ⟪p ∈ U | ∃ j ∈ i, ∃ x ∈ R, kpair0_sat_l(p,j,x) ∧
      SecondReply(w,R,T,E,V,F,L,H,J,i,j,x)⟫ using I
    apply least i hi
    refine graph_onto Z (SecondReply Z w R T E V F L H J i) hu hq ?_ ?_
    · rintro j hj x _ x' _ ⟨y,hy,z,hz,r,hr,p,a,b⟩ ⟨y',hy',z',hz',r',hr',p',a',b'⟩
      obtain rfl := clash_unique Z real finite num.function.1 idx (ord.transitive i hi j hj) hi
        hr hr' a b a' b'
      exact (g.unique hy hz hy' hz' p p').1
    intro x hx
    obtain ⟨y,hy,z,hz,r,hr,p,u⟩ := g.second dec.1 hx
    have f := (gs_follows_iff_l (ZF.modelsKP Z) false real.1 finite num.function.1
      parity dec ((real.2 r).mp hr)).mpr u
    have b : Fits (M := M) false w R T E V F i r := ⟨c,hc,ei,f⟩
    apply Classical.byContradiction
    intro no
    exact win r hr f ((pay r).mpr ⟨hr,i,hi,b,fun j hj a => no ⟨j,hj,y,hy,z,hz,r,hr,p,a,b⟩⟩)

theorem ad_missing (real : Baire_d I w R) (ad : AD_d I) (p : M.Domain) :
    ∃ x, M.mem x R ∧ ¬Ob_d (M := M) p x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,ord,onto,least⟩ := shortest Z real (p := p) (fun x hx =>
    Classical.byContradiction fun bad => no ⟨x,hx,bad⟩)
  exact no_shortest Z real ad ord onto least

/-- The real omitted by the entire family of smaller HODs can be
chosen using AD in a single common model. No UB closure is used. -/
theorem omitted (real : Baire_d I w R) {A S : M.Domain} (s : Seed (M := M) A R S)
    (ad : (relativeModel Z S).SatisfiesSentence Axioms.ad_axiom) :
    ∃ x, M.mem x R ∧ ∀ B U, M.MemberSubset B R → ∀ t : Seed (M := M) B R U,
      (∃ z : (relativeHOD Z t.transitive).Domain, z.val.val = x) → ¬La_d S B := by
  let W := la_model_zf_l S Z s.transitive
  let L := relativeModel Z S
  have j := la_inner_l Z s.transitive
  let a := s.real Z
  have det := (ad_axiom_sat_l (ZF.modelsKP W)).mp ad
  obtain ⟨_,space⟩ := reflect_reals Z W j (r := a) real
  obtain ⟨g,pow⟩ := ZF.exists_powerSet W a
  obtain ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP W)).total a g
  obtain ⟨x,hx,nx⟩ := ad_missing W space det p
  obtain ⟨F,finite⟩ := ZF.fseq_space_exists_l I Z real.1 w
  have localSet B (hB : M.mem B g.val) : M.MemberSubset B R ∧ La_d S B := by
    obtain ⟨b,hb,rfl⟩ := (j.full g B).mp hB
    exact ⟨(image_subset_iff_l _ j.inj j.full).mpr ((pow b).mp hb),b.property⟩
  have alt : Alternatives (M := M) R g.val F := by
    intro B D U hB hD t Q hQ
    let d : L.Domain := ⟨D,(localSet D hD).2⟩
    let q : L.Domain := ⟨Q,subsets Z t s (localSet B hB).2 Q hQ⟩
    exact alternative_of_inner_ad Z W j (r := a) real finite det d q
  have cmp : ThetaSeparates Z R g.val := by
    intro B D U V θ hB hD t u ht hu y
    have sb := (localSet B hB).1
    have sd := (localSet D hD).1
    have le : M.MemberSubset θ θ := fun _ => id
    exact ⟨(theta_iff_inclusion Z u t real finite sd sb (alt hD hB u) hu ht).mp le y,
      (theta_iff_inclusion Z t u real finite sb sd (alt hB hD t) ht hu).mp le y⟩
  refine ⟨x.val,hx,?_⟩
  intro B U sub t cap mem
  let b : L.Domain := ⟨B,mem⟩
  have bg : L.mem b g := (pow b).mpr (fun y hy => sub y.val hy)
  exact nx (RelativeCode.ob_of_capture Z W j hp hx cmp ⟨B,U,bg,t,cap⟩)

theorem choice_of_pair_basis (pair : WoodinPairAD) (cap : WoodinPointwise)
    (basis : LocalRealBasis) : WoodinChoice := by
  intro M C cnt u w R Γ real good
  let Z := ZFC.models_zf_l C
  obtain ⟨S,s⟩ := seed_exists Z Γ R
  refine ⟨S,flip s,?_⟩
  have sep : ThetaSeparates Z R Γ := pair.wadge.theta M C cnt u.woodins real good
  let W := la_model_zf_l S Z s.transitive
  obtain ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP W)).total (s.real Z) (gamma Z s)
  refine choice_of_local Z real good s sep ?_
    (ob_pair_components_l W p (ob_parameter_l W p) hp).2 ?_
  · intro A hA
    obtain ⟨T,t⟩ := seed_exists Z A R
    obtain ⟨_,_,v,av,_,det⟩ := pair M C cnt u.woodins real good hA hA
    obtain ⟨x,hx,miss⟩ := omitted Z real v det
    obtain ⟨D,U,hD,d,z,eq⟩ := cap M C cnt u real good x hx
    obtain ⟨sd,ub⟩ := (good D).mp hD
    have hd : (relativeModel Z U).mem z.val (d.real Z) := by
      change M.mem z.val.val R
      rw [eq]
      exact hx
    obtain ⟨b,Y,sub,⟨r,hr,ob⟩,bseed,y,ey⟩ := basis M C cnt u.woodins real sd ub d z.val hd z.property
    have j := la_inner_l Z d.transitive
    have sb : M.MemberSubset b.val R := (image_subset_iff_l _ j.inj j.full).mpr sub
    have bs := bseed.image Z (la_model_zf_l U Z d.transitive) j
    obtain ⟨y',hy'⟩ := nested_hod Z (la_model_zf_l U Z d.transitive) j bseed y
    have out : ¬La_d T b.val := fun h => miss b.val Y.val sb bs
      ⟨y',hy'.trans ((congrArg Subtype.val ey).trans eq)⟩ (subsets Z t v av b.val h)
    obtain ⟨F,finite⟩ := ZF.fseq_space_exists_l (pairs C) Z real.1 w
    obtain ⟨_,K,k,ak,dk,ad⟩ := pair M C cnt u.woodins real good hA hD
    have wk := la_model_zf_l K Z k.transitive
    let b' : (relativeModel Z K).Domain := ⟨b.val,subsets Z d k dk b.val b.property⟩
    have alt Q (hQ : La_d T Q) : Alternative (M := M) R F b.val Q :=
      alternative_of_inner_ad Z wk (la_inner_l Z k.transitive) (r := k.real Z) real finite
        ((ad_axiom_sat_l (ZF.modelsKP wk)).mp ad) b' ⟨Q,subsets Z t k ak Q hQ⟩
    obtain ⟨_,_,cover⟩ := cover_of_alternative Z t bs real finite sb alt out
    exact ⟨b.val,Y.val,sb,⟨D,U,hD,d,r,b,hr,rfl,ob⟩,bs,
      cover.param_mem Z t bs ((good A).mp hA).1⟩
  · intro x hx
    exact RelativeCode.ob_of_capture Z W (la_inner_l Z s.transitive) hp hx sep
      (cap M C cnt u real good x.val hx)

theorem choice_of_ad_basis (ad : WoodinAD) (cap : WoodinPointwise)
    (basis : LocalRealBasis) : WoodinChoice :=
  choice_of_pair_basis ad.pair cap basis

open Lean in
run_cmd do
  for n in [``ad_missing, ``omitted, ``choice_of_pair_basis, ``choice_of_ad_basis] do
    if (← Lean.collectAxioms n).contains ``sorryAx then
      throwError "Incomplete proof of {n}"

end UltimateL.Intro.Remark44

#print axioms UltimateL.Intro.Remark44.ad_missing
#print axioms UltimateL.Intro.Remark44.omitted
#print axioms UltimateL.Intro.Remark44.choice_of_pair_basis
