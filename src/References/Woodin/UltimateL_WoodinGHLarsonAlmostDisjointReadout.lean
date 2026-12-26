import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointCodingReal
import YesMetaZFC.Model.Forcing.Extension.GenericSet

/-! A native almost-disjoint coding readout. Only old conditions and
old task rows are read in the larger model. In particular its powerset
of the old ordinal need not agree with the old powerset. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Pmax Pmax.Prep
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The one-way condition facts needed for the readout, with literal
bounds on stems. The transferred poset need not contain newly available
pairs and no claim about the ambient powerset is made. -/
structure GhLarsonADReadData (w Y T P R : M.Domain) : Prop where
  pair : ∀ p, M.mem p P → ∃ s F, KPair_d M p s F
  bound : ∀ p s F, M.mem p P → KPair_d M p s F →
    ∃ b, M.mem b w ∧ M.MemberSubset s b
  edge : ∀ {p q s F t H}, M.mem p P → M.mem q P →
    KPair_d M p s F → KPair_d M q t H →
    Rd_entry_d p q R → Co_code_extend_d Y T t H s F

include Z in
theorem gh_larson_ad_read_data {w κ B Y T P R : M.Domain}
    (O : Co_code_poset_d K w κ B Y T P R) (hw : M.IsOmega w) :
    GhLarsonADReadData (M:=M) w Y T P R := by
  refine ⟨?_,?_,fun pp pq t t' e => (O.edge pp pq t t').mp e⟩
  · intro p pp
    obtain ⟨s,F,tag,_⟩ := (O.point p).mp pp
    exact ⟨s,F,tag⟩
  · intro p s F pp tag
    obtain ⟨t,G,tag',c⟩ := (O.point p).mp pp
    obtain ⟨rfl,rfl⟩ := J.injective tag tag'
    exact ZF.finite_nat_bound_l J Z hw c.2.1 c.1

include Z in
theorem gh_larson_ad_code_of_task_hits {w κ B V Y T P R H : M.Domain}
    (O : GhLarsonADReadData (M:=M) w Y T P R)
    (hw : M.IsOmega w) (fn : Fn0_d κ Y T)
    (g : Poset_filter_d M P R P H)
    (hits : ∀ i, M.mem i κ → ∀ n, M.mem n w →
      ∃ p, M.mem p H ∧ Co_code_member0_d V B Y T i n p) :
    ∃ a, Co_code_real_d w B T a ∧
      ∀ m, M.mem m a ↔ M.mem m w ∧ Co_code_real_member0_d V H m := by
  obtainₛ a,read := ⟪m ∈ w | Co_code_real_member0_d(V,H,m)⟫ using J
  refine ⟨a,⟨fun m ma => ((read m).mp ma).1,?_⟩,read⟩
  intro i z iz
  have ik := (fn.bound_l iz).1
  constructor
  · intro iB n nw
    obtain ⟨p,pg,s,sV,F,FV,tag,h⟩ := hits i ik n nw
    rcases h with ⟨no,_⟩ | ⟨_,t,_,it,m,ms,nm,mt⟩
    · exact (no iB).elim
    · have eq := (fn0_function_l K fn).1.2 i t z it iz
      obtain ⟨b,bw,sb⟩ := O.bound p s F (g.1 p pg).1 tag
      have mw := (hw.isOrdinal K).transitive b bw m (sb m ms)
      exact ⟨m,(read m).mpr ⟨mw,p,pg,s,sV,F,FV,tag,ms⟩,nm,eq ▸ mt⟩
  · intro cof
    apply Classical.byContradiction
    intro no
    obtain ⟨n,_,nw⟩ := hw.1.1
    obtain ⟨p,pg,s,_,F,_,tag,h⟩ := hits i ik n nw
    rcases h with ⟨_,iF⟩ | ⟨iB,_⟩
    · have pp := (g.1 p pg).1
      obtain ⟨b,bw,bound⟩ := O.bound p s F pp tag
      obtain ⟨m,ma,bm,mz⟩ := cof b bw
      obtain ⟨_,q,qg,t,_,G,_,qtag,mt⟩ := (read m).mp ma
      obtain ⟨v,vg,vp,vq⟩ := g.2.2.2 p q pg qg
      have vv := (g.1 v vg).1
      obtain ⟨a',D,vtag⟩ := O.pair v vv
      have qq := (g.1 q qg).1
      have av := (O.edge vv qq vtag qtag vq).1 m mt
      have ms : M.mem m s := by
        apply Classical.byContradiction
        intro nots
        exact (O.edge vv pp vtag tag vp).2.2 m av nots i iF z (fn.bound_l iz).2 iz mz
      exact KP.mem_irrefl_d K b (((hw.isOrdinal K).mem bw).transitive m (bound m ms) b bm)
    · exact no iB

include Z in
/-- The actual code follows from an internal filter meeting each of the
actual tasks. Only the one-way transferred condition facts are used. -/
theorem gh_larson_ad_code_of_filter {w κ B V Y T P R A H : M.Domain}
    (O : GhLarsonADReadData (M:=M) w Y T P R)
    (hw : M.IsOmega w) (fn : Fn0_d κ Y T)
    (g : Poset_filter_d M P R P H)
    (tasks : ∀ i, M.mem i κ → ∀ n, M.mem n w → ∃ D, M.mem D A ∧ Co_code_task0_d V B Y T P i n D)
    (meet : ∀ D, M.mem D A → ∃ p, M.mem p H ∧ M.mem p D) :
    ∃ a, Co_code_real_d w B T a := by
  obtain ⟨a,code,_⟩ := gh_larson_ad_code_of_task_hits Z O hw fn g (by
    intro i ik n nw
    obtain ⟨D,dA,task⟩ := tasks i ik n nw
    obtain ⟨p,pH,pD⟩ := meet D dA
    exact ⟨p,pH,(task.2 p (g.1 p pH).1).mp pD⟩)
  exact ⟨a,code⟩

#print axioms gh_larson_ad_read_data
#print axioms gh_larson_ad_code_of_task_hits
#print axioms gh_larson_ad_code_of_filter
include Z in
/-- A member-full map transports the readout data without claiming that
the image poset contains all conditions definable in the larger model. -/
theorem gh_larson_ad_read_data_image
    {N : Structure.{v}} (W : N.Models ZF) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (ef : ∀ a y, N.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    {w Y T P R : M.Domain} (O : GhLarsonADReadData (M:=M) w Y T P R) :
    GhLarsonADReadData (M:=N) (e w) (e Y) (e T) (e P) (e R) := by
  let L := kp_pair_l (ZF.modelsKP W)
  have me {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have re a b C : Rd_entry_d a b C ↔ Rd_entry_d (e a) (e b) (e C) :=
    image_entry_iff_l e ei ef (KP.exists_pair K) W.1 a b C
  have ext {t H s F} (x : Co_code_extend_d Y T t H s F) :
      Co_code_extend_d (e Y) (e T) (e t) (e H) (e s) (e F) := by
    refine ⟨(image_subset_iff_l e ei ef).mpr x.1,
      (image_subset_iff_l e ei ef).mpr x.2.1,?_⟩
    intro m ms mt j jH z zY jz mz
    obtain ⟨a,as',rfl⟩ := (ef s m).mp ms
    obtain ⟨i,iH,rfl⟩ := (ef H j).mp jH
    obtain ⟨b,bY,rfl⟩ := (ef Y z).mp zY
    exact x.2.2 a as' (fun at' => mt (me.mpr at')) i iH b bY ((re i b T).mpr jz) (me.mp mz)
  refine ⟨?_,?_,?_⟩
  · intro p pp
    obtain ⟨a,ap,rfl⟩ := (ef P p).mp pp
    obtain ⟨s,F,tag⟩ := O.pair a ap
    exact ⟨e s,e F,image_kpair_l e ef tag⟩
  · intro p s F pp tag
    obtain ⟨a,ap,rfl⟩ := (ef P p).mp pp
    obtain ⟨t,H,tag'⟩ := O.pair a ap
    obtain ⟨rfl,rfl⟩ := L.injective tag (image_kpair_l e ef tag')
    obtain ⟨b,bw,tb⟩ := O.bound a t H ap tag'
    exact ⟨e b,me.mpr bw,(image_subset_iff_l e ei ef).mpr tb⟩
  · intro p q s F t H pp qq pt qt pq
    obtain ⟨a,ap,rfl⟩ := (ef P p).mp pp
    obtain ⟨b,bp,rfl⟩ := (ef P q).mp qq
    obtain ⟨s',F',tag⟩ := O.pair a ap
    obtain ⟨t',H',tag'⟩ := O.pair b bp
    obtain ⟨rfl,rfl⟩ := L.injective pt (image_kpair_l e ef tag)
    obtain ⟨rfl,rfl⟩ := L.injective qt (image_kpair_l e ef tag')
    exact ext (O.edge ap bp tag tag' ((re a b R).mpr pq))

include Z in
/-- The actual filter of a ground-generic extension codes the old B in
the larger model. All ground task sets remain actual globally dense sets. -/
theorem gh_larson_ad_code_of_image_filter
    {N : Structure.{v}} (W : N.Models ZF) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (ef : ∀ a y, N.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    {w κ B V Y T P R A : M.Domain} {H : N.Domain}
    (O : GhLarsonADReadData (M:=M) w Y T P R)
    (hw : M.IsOmega w) (fn : Fn0_d κ Y T)
    (g : Gset_d (e P) (e R) (e P) (e A) H)
    (tasks : ∀ i, M.mem i κ → ∀ n, M.mem n w → ∃ D, M.mem D A ∧
      Co_code_task0_d V B Y T P i n D ∧ Dense_set_d M P R P D) :
    ∃ a, Co_code_real_d (e w) (e B) (e T) a := by
  let K' := ZF.modelsKP W
  have me {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have re a b C : Rd_entry_d a b C ↔ Rd_entry_d (e a) (e b) (e C) :=
    image_entry_iff_l e ei ef (KP.exists_pair K) W.1 a b C
  have hw' := image_omega_kp_l e ei ef Z K' hw
  have fn' : Fn0_d (e κ) (e Y) (e T) := fn0_of_function_l K' (image_function_l
    (hEN := W.1) (hPN := KP.exists_pair K') e ei ef (fn0_function_l K fn))
  have fg : Poset_filter_d N (e P) (e R) (e P) H :=
    ⟨g.proper,g.inhabited,g.upward,g.directed⟩
  obtain ⟨x,code,_⟩ := gh_larson_ad_code_of_task_hits W
    (gh_larson_ad_read_data_image Z W e ei ef O) hw' fn' fg (by
      intro i ik n nw
      obtain ⟨i₀,ik₀,ei₀⟩ := (ef κ i).mp ik
      obtain ⟨n₀,nw₀,en₀⟩ := (ef w n).mp nw
      subst i
      subst n
      obtain ⟨D,dA,task,dense⟩ := tasks i₀ ik₀ n₀ nw₀
      have dense' := image_global_dense_kp_l W.1 e ei ef K dense
      obtain ⟨z,zh⟩ := g.inhabited
      obtain ⟨p,ph,pd⟩ := g.meets z zh (e D) (me.mpr dA)
        (fun q hq => dense'.2 q hq.1 hq.2.1)
      obtain ⟨p,pD,rfl⟩ := (ef D p).mp pd
      obtain ⟨s,sV,F,FV,t,h⟩ := (task.2 p (task.1 p pD)).mp pD
      refine ⟨e p,ph,e s,me.mpr sV,e F,me.mpr FV,image_kpair_l e ef t,?_⟩
      rcases h with ⟨no,iF⟩ | ⟨iB,z,zY,iz,m,ms,nm,mz⟩
      · exact .inl ⟨fun iB => no (me.mp iB),me.mpr iF⟩
      · exact .inr ⟨me.mpr iB,e z,me.mpr zY,(re i₀ z T).mp iz,
          e m,me.mpr ms,me.mpr nm,me.mpr mz⟩)
  exact ⟨x,code⟩

#print axioms gh_larson_ad_read_data_image
#print axioms gh_larson_ad_code_of_image_filter

include Z in
/-- The canonical-name interpretation in a genuine generic extension
contains a real coding the old B, once the indicated old tasks are dense.
The ambient P(κ) may strictly exceed the image of the old one. -/
theorem gh_larson_ad_generic_extension_code
    {w κ B V Y T P R : M.Domain} {G : M.Domain → Prop}
    (O : Co_code_poset_d K w κ B Y T P R) (hw : M.IsOmega w) (fn : Fn0_d κ Y T)
    (g : Generic_d M P R P G)
    (tasks : ∀ i, M.mem i κ → ∀ n, M.mem n w → ∃ D,
      Co_code_task0_d V B Y T P i n D ∧ Dense_set_d M P R P D) :
    ∃ e : M.Domain → (extension_l M Z P R P G).Domain,
      (∀ x, Gval_d M P R P G x (e x)) ∧ Function.Injective e ∧
      (∀ x y, (extension_l M Z P R P G).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y) ∧
      ∃ a, Co_code_real_d (e w) (e B) (e T) a := by
  obtain ⟨b,bG⟩ := g.inhabited
  obtain ⟨e,ev,ef,ei⟩ := check_map_l O.order Z g bG
  have value x := (gval_check_map_l O.order Z g bG e ev x (e x)).mpr rfl
  obtain ⟨H,_,gs⟩ := Generic_d.value_set_l Z O.order g e value
  obtain ⟨A,pow⟩ := ZF.exists_powerSet Z P
  refine ⟨e,value,ei,ef,gh_larson_ad_code_of_image_filter Z (V := V) (preserves_zf_l O.order Z g)
    e ei ef (gh_larson_ad_read_data Z O hw) hw fn (gs A) ?_⟩
  intro i ik n nw
  obtain ⟨D,t,d⟩ := tasks i ik n nw
  exact ⟨D,(pow D).mpr t.1,t,d⟩

#print axioms gh_larson_ad_generic_extension_code

end UltimateL.Intro.RankMarker
