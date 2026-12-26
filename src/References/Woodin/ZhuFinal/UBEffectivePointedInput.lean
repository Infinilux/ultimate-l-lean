import UBEffectiveZhuMeasure
import UBPointedFrameSplit
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

set_predicate EffOverwriteDigit / eff_overwrite_digit_m (w n g a p) in M satisfies eff_overwrite_digit_read :=
  ⟪∃i∈w,∃v∈w,kpair0_sat_l(p,i,v)∧((i∈n∧rd_entry0_sat_l(i,v,a))∨
    (i∉n∧rd_entry0_sat_l(i,v,g)))⟫
theorem eff_overwrite_digit_delta {n} (w k g a p:Term n):
    (eff_overwrite_digit_m w k g a p).IsDelta0:=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.disj (.conj (.mem ..) (rd_entry0_delta_l ..)) (.conj (.neg (.mem ..)) (rd_entry0_delta_l ..)))))

include Z in
theorem eff_tail_le {w R T F E L H f g n:M.Domain}(real:Baire_d J w R)
    (base:EffGameBase Z w T F E L H)(fr:M.mem f R)(gr:M.mem g R)(nw:M.mem n w)
    (tail:∀i,M.mem i w→¬M.mem i n→∀a,Rd_entry_d i a f↔Rd_entry_d i a g):
    VpRudLe w T f g:=by
  have ff:=(real.2 f).mp fr
  obtain ⟨a,af,cut,_⟩:=ds_prefix_l J Z real.1 ff nw
  have ah:=base.tr F base.fh a ((base.space a).mpr ⟨n,nw,af⟩)
  obtain ⟨S,C,ctx⟩:=eff_context_exists Z (y:=g) real.1 base.tr base.rud base.wh
  obtain ⟨P,ph,plaw⟩:=base.rud.exists_l K .prod base.wh base.wh base.wh
  let φ:Delta0UnarySchema 4:={
    code := closedₛ eff_overwrite_digit_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ eff_overwrite_digit_delta .. }
  let ρ:Env M 4:=⟨fun i=>[w,n,g,a].get i,fun _=>w⟩
  apply ctx.le Z
  apply ctx.sep Z φ ρ (Fin.cases (ctx.enclose_low Z base.wh) (Fin.cases
    (ctx.enclose_low Z (base.tr w base.wh n nw)) (Fin.cases
    (ctx.enclose Z (ctx.ymem Z) (ctx.real_subset Z ((real.2 g).mp gr))) (Fin.cases
      (ctx.enclose_low Z ah) (fun i=>i.elim0))))) (ctx.enclose_low Z ph)
  intro p
  have read : φ.toUnarySchema.denote ρ p↔EffOverwriteDigit w n g a p:=by
    simp only [schema_read,φ];rw [eff_overwrite_digit_read Z.1];rfl
  rw [read]
  constructor
  · intro pf
    obtain ⟨i,iw,v,vw,ip⟩:=(fn0_of_function_l K ff).1 p pf
    refine ⟨(plaw p).mpr ⟨i,v,iw,vw,ip⟩,i,iw,v,vw,ip,?_⟩
    by_cases ino:M.mem i n
    · exact .inl ⟨ino,(cut.2 i v).mpr ⟨ino,p,ip,pf⟩⟩
    · exact .inr ⟨ino,(tail i iw ino v).mp ⟨p,ip,pf⟩⟩
  · rintro ⟨_,i,iw,v,_,ip,rr⟩
    have iv:Rd_entry_d i v f:=rr.elim (fun h=>((cut.2 i v).mp h.2).2) (fun h=>(tail i iw h.1 v).mpr h.2)
    obtain ⟨q,iq,qf⟩:=iv
    exact (kpair_unique_l M Z.1 iq ip) ▸ qf

theorem eff_pointed_input_above {w R S T E L H z x n b : M.Domain}
    (real:Baire_d J w R)(base:EffGameBase Z w S T E L H)
    (zr : M.mem z R) (xr : M.mem x R) (br : M.mem b R)
    (fixed : Re_d J L x z) (nw : M.mem n w) :
    ∃ a,M.mem a R ∧ Re_d J L a z ∧ VpRudLe w S b a ∧
      ∀ i,M.mem i n → ∀ q,Rd_entry_d i q a ↔ Rd_entry_d i q x := by
  have xf := (real.2 x).mp xr
  have zf := (real.2 z).mp zr
  have bf := (real.2 b).mp br
  obtain ⟨t,tf,tz,tb⟩ := base.clock.join zf bf
  obtain ⟨p,pf,pc,_⟩ := ds_prefix_l J Z real.1 xf nw
  obtain ⟨a,af,ar⟩ := vp_overwrite_prefix Z real.1 nw pf tf
  have aa := (real.2 a).mpr af
  have same i (in' : M.mem i n) q : Rd_entry_d i q a ↔ Rd_entry_d i q x := by
    have iw := (real.1.isOrdinal K).transitive n nw i in'
    exact (ar i q).trans ⟨fun ⟨_,h⟩=>h.elim (fun h=>((pc.2 i q).mp h.2).2) (fun h=>(h.1 in').elim),
      fun h=>⟨iw,.inl ⟨in',(pc.2 i q).mpr ⟨in',h⟩⟩⟩⟩
  have aze : Re_d J L a z := by
    refine restrict_by (Z:=Z) base.clock.left.1 af zf ?_
    intro i n' q in' iq
    have tx := (fixed.2 i q).mp iq
    obtain ⟨j,ij,jq⟩ := tx
    obtain rfl := base.clock.left.1.1.2 i n' j in' ij
    by_cases nn : M.mem n' n
    · exact (same n' nn q).mpr jq
    · obtain ⟨j,ij,jq⟩ := (tz.2 i q).mp iq
      obtain rfl := base.clock.left.1.1.2 i n' j in' ij
      exact (ar n' q).mpr ⟨base.clock.left.1.output_mem_of_pairMember in',.inr ⟨nn,jq⟩⟩
  obtain ⟨u,uf,au⟩ := re_exists_l J Z base.clock.right.1 af
  have ur := (real.2 u).mpr uf
  have tail i (iw : M.mem i w) (ni : ¬ M.mem i n) q :
      Rd_entry_d i q b ↔ Rd_entry_d i q u := by
    obtain ⟨j,jw,ij⟩ := base.clock.right.1.2.2 i iw
    have jn : ¬ M.mem j n := fun jn=>ni ((real.1.members_areOrdinals K n nw).transitive j jn i (base.clock.lowH i j ij))
    have first (f r : M.Domain) (rel : Re_d J H r f) :
        Rd_entry_d i q f ↔ Rd_entry_d j q r := (rel.2 i q).trans
      ⟨fun ⟨k,ik,kq⟩=>base.clock.right.1.1.2 i j k ij ik ▸ kq,fun jq=>⟨j,ij,jq⟩⟩
    exact (first b t tb).trans ((ar j q).trans ⟨fun ⟨_,u⟩=>u.elim
      (fun h=>(jn h.1).elim) And.right,fun jq=>⟨jw,.inr ⟨jn,jq⟩⟩⟩).symm |>.trans (first u a au).symm
  have bu := eff_tail_le Z real base br ur nw tail
  have ua := eff_game_reindex Z base af uf true au
  exact ⟨a,aa,aze,vp_rud_le_trans Z real.1 bu ua,same⟩

theorem eff_pointed_response_cylinder {w R S B T E L H σ z x r n b : M.Domain}
    (real:Baire_d J w R)(base:EffGameBase Z w S T E L H)
    (σf : M.IsSetFunctionFromTo J σ T w)
    (win : ∀ p,M.mem p R → Gm_follows_d J false w σ p → EffResponse Z w R S B L H p)
    (zr : M.mem z R) (xr : M.mem x R) (rr : M.mem r R)
    (rx : Re_d J L r x) (rf : Gm_follows_d J false w σ r)
    (fixed : Re_d J L x z) (nw : M.mem n w) (br : M.mem b R) :
    ∃ p a y,M.mem p R ∧ M.mem a R ∧ M.mem y R ∧
      Gm_follows_d J false w σ p ∧ Re_d J L p a ∧ Re_d J H p y ∧
      Re_d J L a z ∧ M.mem y B ∧ VpRudLe w S b y ∧
      ∀ i,M.mem i n → ∀ q,Rd_entry_d i q p ↔ Rd_entry_d i q r := by
  obtain ⟨a,ar,az,ba,agree⟩ := eff_pointed_input_above Z real base zr xr br fixed nw
  have af := (real.2 a).mp ar
  obtain ⟨t,tf,tl,_⟩ := base.clock.join af af
  obtain ⟨p,pf,follow,opp⟩ := battle Z false real.1 base.space σf tf
  have pr := (real.2 p).mpr pf
  obtain ⟨a',ar',y,yr,yB,pa',py,ay⟩ := win p pr follow
  have pa : Re_d J L p a := by
    refine restrict_by (Z:=Z) base.clock.left.1 pf af ?_
    intro i j q ij iq
    obtain ⟨k,ik,kq⟩ := (tl.2 i q).mp iq
    obtain rfl := base.clock.left.1.1.2 i j k ij ik
    exact opp j (base.clock.left.1.output_mem_of_pairMember ij) (base.clock.even i j ij) q kq
  have ea := re_unique_l J Z.1 pa' pa
  subst a'
  have ev i (in' : M.mem i n) (even : Gm_turn_d J true w i) u v
      (iu : Rd_entry_d i u p) (iv : Rd_entry_d i v r) : u=v := by
    obtain ⟨j,jw,ji⟩ := base.clock.cover i ((real.1.isOrdinal K).transitive n nw i in')
    rcases ji with le|ri
    · have jn : M.mem j n := (base.clock.lowL j i le).elim (fun eq=>eq.symm ▸ in')
        (fun ji=>(real.1.members_areOrdinals K n nw).transitive i in' j ji)
      have ja := (pa.2 j u).mpr ⟨i,le,iu⟩
      have jx := (rx.2 j v).mpr ⟨i,le,iv⟩
      exact ((real.2 x).mp xr).1.2 j u v ((agree j jn u).mp ja) jx
    · exact (base.clock.odd j i ri even).elim
  have eq := vp_follows_prefix_agree Z real.1 nw σf pf ((real.2 r).mp rr) follow rf ev
  refine ⟨p,a,y,pr,ar,yr,follow,pa,py,az,yB,vp_rud_le_trans Z real.1 ba ay,fun i in' q=>⟨?_,?_⟩⟩
  · intro ip
    obtain ⟨v,_,iv⟩ := ((real.2 r).mp rr).2.2 i ((real.1.isOrdinal K).transitive n nw i in')
    exact (eq i in' q v ip iv).symm ▸ iv
  · intro ir
    obtain ⟨v,_,iv⟩ := pf.2.2 i ((real.1.isOrdinal K).transitive n nw i in')
    exact eq i in' v q iv ir ▸ iv

include Z in
theorem eff_low {w T o x y:M.Domain}(hw:M.IsOmega w)(low:RelLe o T y)
    (le:VpRudLe w T x y):RelLe o x y:=by
  obtain ⟨S,s⟩:=seed_exists Z T y
  obtain ⟨U,u⟩:=seed_exists Z o y
  exact (rel_le_seed Z u).mpr (seed_mono_both Z s ((rel_le_seed Z u).mp low)
    (u.contains_right Z) u.transitive (vp_rud_le_constructible Z hw s le))

theorem eff_pointed_frame_split {w R S o B T E L H σ z N U : M.Domain}
    (real:Baire_d J w R)(ad:AD_d J)(base:EffGameBase Z w S T E L H)(np:Npair_d J w N)
    (sord:∀a,M.mem a o→M.IsOrdinal a)(low:∀y,M.mem y R→RelLe o S y)
    (σf : M.IsSetFunctionFromTo J σ T w)
    (win : ∀ p,M.mem p R → Gm_follows_d J false w σ p → EffResponse Z w R S B L H p)
    (law : ∀ a,M.mem a U ↔ M.mem a T ∧ VpPointedNode Z w R L H σ z N a) :
    ∀ a,M.mem a U → Sp_d J w N U a := by
  intro a au
  obtain ⟨af,r,x,y,t,fr,rp,at'⟩ := (law a).mp au
  obtain ⟨m,mw,af⟩ := (base.space a).mp af
  obtain ⟨rr,xr,yr,fol,rx,ry,xz⟩ := fr
  have zr := (real.2 z).mpr (by
    obtain ⟨v,vf,vx⟩ := re_exists_l J Z base.clock.left.1 ((real.2 x).mp xr)
    exact (re_unique_l J Z.1 vx xz) ▸ vf)
  obtain ⟨b,br,missing⟩ := relative_degree_not_top Z real ad yr sord (S:=o)
  obtain ⟨n,nw,hl,hr⟩ := vp_two_clock_bound Z base.clock mw
  obtain ⟨r',x',y',rr',xr',yr',fol',rx',ry',xz',_,by',same⟩ :=
    eff_pointed_response_cylinder Z real base σf win zr xr rr rx fol xz nw br
  have neq : y ≠ y' := fun eq=>missing (eff_low Z real.1 (low y yr) (eq.symm ▸ by'))
  obtain ⟨t',tf',rp'⟩ := rp_exists_l J Z np ((real.2 y').mp yr') ((real.2 x').mp xr')
  have tf := rp_type_l J Z np ((real.2 y).mp yr) ((real.2 x).mp xr) rp
  have b1 : Branch_d T U t := by
    intro s st sub
    exact (law s).mpr ⟨st,r,x,y,t,⟨rr,xr,yr,fol,rx,ry,xz⟩,rp,sub⟩
  have b2 : Branch_d T U t' := by
    intro s st sub
    exact (law s).mpr ⟨st,r',x',y',t',⟨rr',xr',yr',fol',rx',ry',xz'⟩,rp',sub⟩
  have at'' := vp_frame_sub_transfer Z real base.clock np af hl hr rx ry rx' ry' rp rp' (fun i in' q=>(same i in' q).symm) at'
  exact sp_of_two_l J Z real base.space np ((base.space a).mpr ⟨m,mw,af⟩) yr yr'
    ⟨x,t,xr,(real.2 t).mpr tf,rp,b1,at'⟩
    ⟨x',t',xr',(real.2 t').mpr tf',rp',b2,at''⟩ neq

#print axioms eff_tail_le
#print axioms eff_pointed_input_above
#print axioms eff_pointed_response_cylinder
#print axioms eff_pointed_frame_split
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
